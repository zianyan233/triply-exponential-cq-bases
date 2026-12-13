import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! ### Logic -/

namespace ClockTree

inductive Atom
| first
| last
| tag (b : Bool)

structure Frame where
  V : Type
  label : V → Atom → Prop
  edge : V → Bool → V → Prop

inductive Term
| unit
| mark (a : Atom)
| both (s t : Term)
| out (d : Bool) (t : Term)
| inn (d : Bool) (t : Term)

variable {A B : Frame}

def Holds (G : Frame) : Term → G.V → Prop
  | .unit, _ => True
  | .mark a, x => G.label x a
  | .both s t, x => Holds G s x ∧ Holds G t x
  | .out d t, x => ∃ y, G.edge x d y ∧ Holds G t y
  | .inn d t, x => ∃ y, G.edge y d x ∧ Holds G t y

def atoms : Term → ℕ
  | .unit => 0
  | .mark _ => 1
  | .both s t => atoms s + atoms t
  | .out _ t | .inn _ t => atoms t + 1

structure Sim (A B : Frame) (r : A.V → B.V → Prop) : Prop where
  mark : ∀ {x y}, r x y → ∀ {a}, A.label x a → B.label y a
  out : ∀ {x y}, r x y → ∀ {d u}, A.edge x d u → ∃ v, B.edge y d v ∧ r u v
  inn : ∀ {x y}, r x y → ∀ {d u}, A.edge u d x → ∃ v, B.edge v d y ∧ r u v

theorem Sim.holds {r : A.V → B.V → Prop} (h : Sim A B r) (t : Term) {x y}
    (hxy : r x y) (hxt : Holds A t x) : Holds B t y := by
  induction t generalizing x y with
  | unit => trivial
  | mark a => exact h.mark hxy hxt
  | both _ _ ih jh => exact ⟨ih hxy hxt.1, jh hxy hxt.2⟩
  | out d _ ih =>
    obtain ⟨u, hu, ht⟩ := hxt
    obtain ⟨v, hv, hv'⟩ := h.out hxy hu
    exact ⟨v,hv,ih hv' ht⟩
  | inn d _ ih =>
    obtain ⟨u, hu, ht⟩ := hxt
    obtain ⟨v, hv, hv'⟩ := h.inn hxy hu
    exact ⟨v,hv,ih hv' ht⟩

structure Hom (A B : Frame) where
  f : A.V → B.V
  mark : ∀ {x a}, A.label x a → B.label (f x) a
  edge : ∀ {x d y}, A.edge x d y → B.edge (f x) d (f y)

theorem Hom.holds (h : Hom A B) (t : Term) {x} (ht : Holds A t x) :
    Holds B t (h.f x) := by
  have hs : Sim A B (fun u v => h.f u = v) := by
    constructor
    · rintro u _ rfl a ha
      exact h.mark ha
    · rintro u _ rfl d w hw
      exact ⟨_,h.edge hw,rfl⟩
    · rintro u _ rfl d w hw
      exact ⟨_,h.edge hw,rfl⟩
  exact hs.holds t rfl ht

def pair (A B : Frame) : Frame where
  V := A.V × B.V
  label x a := A.label x.1 a ∧ B.label x.2 a
  edge x d y := A.edge x.1 d y.1 ∧ B.edge x.2 d y.2

theorem holds_pair (t : Term) (x : A.V) (y : B.V) :
    Holds (pair A B) t (x,y) ↔ Holds A t x ∧ Holds B t y := by
  induction t generalizing x y with
  | unit => exact ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩
  | mark _ => rfl
  | both s t ih jh =>
    simp only [Holds,ih,jh]
    tauto
  | out d _ ih =>
    constructor
    · rintro ⟨⟨a,b⟩,⟨ea,eb⟩,ht⟩
      exact ⟨⟨a,ea,((ih a b).mp ht).1⟩,⟨b,eb,((ih a b).mp ht).2⟩⟩
    · rintro ⟨⟨a,ea,ha⟩,⟨b,eb,hb⟩⟩
      exact ⟨(a,b),⟨ea,eb⟩,(ih a b).mpr ⟨ha,hb⟩⟩
  | inn d _ ih =>
    constructor
    · rintro ⟨⟨a,b⟩,⟨ea,eb⟩,ht⟩
      exact ⟨⟨a,ea,((ih a b).mp ht).1⟩,⟨b,eb,((ih a b).mp ht).2⟩⟩
    · rintro ⟨⟨a,ea,ha⟩,⟨b,eb,hb⟩⟩
      exact ⟨(a,b),⟨ea,eb⟩,(ih a b).mpr ⟨ha,hb⟩⟩

def pack {I : Type} (F : I → Frame) : Frame where
  V := (i : I) → (F i).V
  label x a := ∀ i, (F i).label (x i) a
  edge x d y := ∀ i, (F i).edge (x i) d (y i)

theorem holds_pack {I : Type} (F : I → Frame) (t : Term) (x : (pack F).V) :
    Holds (pack F) t x ↔ ∀ i, Holds (F i) t (x i) := by
  induction t generalizing x with
  | unit => exact ⟨fun _ _ => trivial,fun _ => trivial⟩
  | mark _ => rfl
  | both s t ih jh =>
    simp only [Holds,ih,jh]
    exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  | out d s ih =>
    constructor
    · rintro ⟨u,hu,ht⟩ i
      exact ⟨_,hu i,(ih u).mp ht i⟩
    · intro h
      have e : ∀ i, ∃ y, (F i).edge (x i) d y ∧ Holds (F i) s y := h
      choose y hy ty using e
      exact ⟨y,hy,(ih y).mpr ty⟩
  | inn d s ih =>
    constructor
    · rintro ⟨u,hu,ht⟩ i
      exact ⟨_,hu i,(ih u).mp ht i⟩
    · intro h
      have e : ∀ i, ∃ y, (F i).edge y d (x i) ∧ Holds (F i) s y := h
      choose y hy ty using e
      exact ⟨y,hy,(ih y).mpr ty⟩

end ClockTree

/-! ### Layer -/

namespace ClockTree

abbrev Word := List Bool

def line : Frame where
  V := Word × Word
  label x
    | .first => x.1 = []
    | .last => x.2 = []
    | .tag _ => True
  edge x d y := x.2 = d :: y.2 ∧ y.1 = d :: x.1

end ClockTree

/-! ### Trail -/

namespace ClockTree

def revF (D : Frame) : Frame where
  V := D.V
  label := D.label
  edge x d y := D.edge y d x

variable {D : Frame} {a b c l r : D.V} {p s : Word} {d : Bool}

structure Tight (D : Frame) (a : D.V) (d : Bool) (b : D.V) : Prop where
  edge : D.edge a d b
  out : ∀ {e x}, D.edge a e x → e = d ∧ x = b
  inn : ∀ {e x}, D.edge x e b → e = d ∧ x = a

theorem Tight.rev (h : Tight D a d b) : Tight (revF D) b d a := ⟨h.edge,h.inn,h.out⟩

inductive Trail (D : Frame) : D.V → Word → D.V → Prop
| nil (x) : Trail D x [] x
| cons {x b y w z} : Tight D x b y → Trail D y w z → Trail D x (b::w) z

theorem Trail.append (h : Trail D a p b) (k : Trail D b s c) : Trail D a (p ++ s) c := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem Tight.one (h : Tight D a d b) : Trail D a [d] b := .cons h (.nil b)

theorem Trail.zero (h : Trail D a [] b) : a = b := by cases h; rfl

theorem Trail.pop (h : Trail D a (d::s) b) :
    ∃ x, Tight D a d x ∧ Trail D x s b := by
  cases h with
  | cons e g => exact ⟨_,e,g⟩

structure Ends (D : Frame) (l r : D.V) : Prop where
  fst : D.label l .first
  lst : D.label r .last
  tags : ∀ x b, D.label x (.tag b)
  nolast : ∀ {x b y}, D.edge x b y → ¬D.label x .last
  nofirst : ∀ {x b y}, D.edge x b y → ¬D.label y .first

def cut (D : Frame) (l r x : D.V) (v : line.V) :=
  Trail (revF D) x v.1 l ∧ Trail D x v.2 r

theorem Ends.forward (h : Ends D l r) : Sim D line (cut D l r) := by
  constructor
  · rintro x ⟨p,s⟩ ⟨hp,hs⟩ m ht
    cases m with
    | first =>
      cases p with
      | nil => rfl
      | cons b p =>
        obtain ⟨y,e,_⟩ := hp.pop
        exact (h.nofirst e.edge ht).elim
    | last =>
      cases s with
      | nil => rfl
      | cons b s =>
        obtain ⟨y,e,_⟩ := hs.pop
        exact (h.nolast e.edge ht).elim
    | tag => trivial
  · rintro x ⟨p,s⟩ ⟨hp,hs⟩ b y e
    cases s with
    | nil =>
      have g : x = r := hs.zero
      subst x
      exact (h.nolast e h.lst).elim
    | cons f s =>
      obtain ⟨v,u,hv⟩ := hs.pop
      obtain ⟨rfl,rfl⟩ := u.out e
      exact ⟨(b::p,s),⟨rfl,rfl⟩,.cons u.rev hp,hv⟩
  · rintro x ⟨p,s⟩ ⟨hp,hs⟩ b y e
    cases p with
    | nil =>
      have g : x = l := hp.zero
      subst x
      exact (h.nofirst e h.fst).elim
    | cons f p =>
      obtain ⟨v,u,hv⟩ := hp.pop
      obtain ⟨rfl,rfl⟩ := u.out e
      exact ⟨(p,b::s),⟨rfl,rfl⟩,hv,.cons u.rev hs⟩

theorem Ends.reverse (h : Ends D l r) : Sim line D (fun v x => cut D l r x v) := by
  constructor
  · rintro ⟨p,s⟩ x ⟨hp,hs⟩ m hm
    cases m with
    | first =>
      have e : p = [] := hm
      subst p
      have g : x = l := hp.zero
      exact g.symm ▸ h.fst
    | last =>
      have e : s = [] := hm
      subst s
      have g : x = r := hs.zero
      exact g.symm ▸ h.lst
    | tag => exact h.tags _ _
  · rintro ⟨p,s⟩ x ⟨hp,hs⟩ b ⟨q,u⟩ e
    have es : s = b :: u := e.1
    have eq : q = b :: p := e.2
    subst s q
    obtain ⟨y,g,hy⟩ := hs.pop
    exact ⟨y,g.edge,.cons g.rev hp,hy⟩
  · rintro ⟨p,s⟩ x ⟨hp,hs⟩ b ⟨q,u⟩ e
    have eu : u = b :: s := e.1
    have ep : p = b :: q := e.2
    subst u p
    obtain ⟨y,g,hy⟩ := hp.pop
    exact ⟨y,g.edge,hy,.cons g.rev hs⟩

theorem trace_equiv (h : Ends D l r) (w : Word) (tr : Trail D l w r) (t : Term) :
    Holds D t l ↔ Holds line t ([],w) := by
  have g : cut D l r l ([],w) := ⟨.nil _,tr⟩
  exact ⟨h.forward.holds t g,h.reverse.holds t g⟩

end ClockTree

/-! ### Clock -/

namespace ClockTree

abbrev Bit (k : ℕ) := Fin (k+1)

structure Cell (k : ℕ) where
  carry : Bool
  slot : Fin (k+2)
  value : Bool

variable {k : ℕ}

theorem cell_eq {x y : Cell k} (a : x.carry = y.carry)
    (b : x.slot.val = y.slot.val) (c : x.value = y.value) : x = y := by
  cases x; cases y
  cases a
  cases (Fin.ext b)
  cases c
  rfl

theorem cell_card (k : ℕ) :
    ∃ f : Cell k → Bool × Fin (k+2) × Bool, Function.Injective f := by
  refine ⟨fun x => (x.carry,x.slot,x.value),?_⟩
  intro x y h
  obtain ⟨a,g⟩ := Prod.mk.inj h
  obtain ⟨b,c⟩ := Prod.mk.inj g
  exact cell_eq a (congrArg Fin.val b) c

def move (j : Bit k) (x : Cell k) (d : Bool) (y : Cell k) : Prop :=
  x.slot.val ≤ k ∧
  if x.carry then
    y.carry = !d ∧ y.slot.val = x.slot.val + (if d then 0 else 1) ∧
    (x.slot.val = j.val → x.value = !d) ∧
    y.value = (if x.slot.val = j.val then d else x.value)
  else
    d = false ∧ y.carry = decide (x.slot.val = 0) ∧ y.slot.val = x.slot.val - 1 ∧
    y.value = x.value ∧ (x.slot.val = j.val + 1 → x.value = false)

def slotFrame (j : Bit k) : Frame where
  V := Cell k
  label x
    | .first => x.carry = false ∧ x.slot.val = k ∧ x.value = false
    | .last => x.carry = true ∧ x.slot.val = k+1
    | .tag _ => True
  edge := move j

abbrev timer (k : ℕ) := pack (@slotFrame k)

abbrev Tape := ℕ → Bool

def snap (k : ℕ) (b : Bool) (i : ℕ) (s : Tape) : (timer k).V :=
  fun j => ⟨b, ⟨min i (k+1),by omega⟩, s j.val⟩

def center (k i : ℕ) : Bit k := ⟨min i k,by omega⟩

theorem central (k i : ℕ) (b : Bool) (s : Tape) :
    ((snap k b i s (center k i)) : Cell k).slot.val ≤ k →
      ((snap k b i s (center k i)) : Cell k).slot.val = (center k i).val := by
  change min i (k+1) ≤ k → min i (k+1) = min i k
  omega

variable {j : Bit k} {x y z : Cell k} {d : Bool}

theorem local_out (a : move j x d y) (b : move j x d z) : y = z := by
  unfold move at a b
  split at a <;> rename_i h
  · rw [if_pos h] at b
    exact cell_eq (a.2.1.trans b.2.1.symm) (a.2.2.1.trans b.2.2.1.symm)
      (a.2.2.2.2.trans b.2.2.2.2.symm)
  · rw [if_neg h] at b
    exact cell_eq (a.2.2.1.trans b.2.2.1.symm) (a.2.2.2.1.trans b.2.2.2.1.symm)
      (a.2.2.2.2.1.trans b.2.2.2.2.1.symm)

theorem local_in (a : move j x d y) (b : move j z d y) : x = z := by
  have hc : x.carry = z.carry := by
    by_contra ne
    cases hx : x.carry <;> cases hz : z.carry <;> simp [hx,hz] at ne
    · simp only [move,hx,Bool.false_eq_true,if_false] at a
      simp only [move,hz,if_true] at b
      have hd := a.2.1
      subst d
      have hh := a.2.2.1.symm.trans b.2.1
      simp only [Bool.not_false,decide_eq_true_eq] at hh
      have he := a.2.2.2.1.symm.trans b.2.2.1
      simp at he
      omega
    · simp only [move,hz,Bool.false_eq_true,if_false] at b
      simp only [move,hx,if_true] at a
      have hd := b.2.1
      subst d
      have hh := b.2.2.1.symm.trans a.2.1
      simp only [Bool.not_false,decide_eq_true_eq] at hh
      have he := b.2.2.2.1.symm.trans a.2.2.1
      simp at he
      omega
  cases hx : x.carry
  · simp only [move,←hc,hx,Bool.false_eq_true,if_false] at a b
    have hh := a.2.2.1.symm.trans b.2.2.1
    have he := a.2.2.2.1.symm.trans b.2.2.2.1
    have hm : x.slot.val = 0 ↔ z.slot.val = 0 :=
      ⟨fun u => of_decide_eq_true (hh.symm.trans (decide_eq_true u)),
       fun u => of_decide_eq_true (hh.trans (decide_eq_true u))⟩
    exact cell_eq hc (by omega) (a.2.2.2.2.1.symm.trans b.2.2.2.2.1)
  · simp only [move,←hc,hx,if_true] at a b
    have he := Nat.add_right_cancel (a.2.2.1.symm.trans b.2.2.1)
    apply cell_eq hc he
    by_cases h : x.slot.val = j.val
    · exact (a.2.2.2.1 h).trans (b.2.2.2.1 (he.symm.trans h)).symm
    · have hv := a.2.2.2.2.symm.trans b.2.2.2.2
      simpa only [←he,if_neg h] using hv

theorem out_digit (e : move j x d y) (h : x.slot.val ≤ k → x.slot.val = j.val) :
    d = if x.carry then !x.value else false := by
  have h' := h e.1
  cases hx : x.carry
  · simp only [move,hx,Bool.false_eq_true,if_false] at e ⊢
    exact e.2.1
  · simp only [move,hx,if_true] at e ⊢
    simp [e.2.2.2.1 h']

theorem in_digit (e : move j x d y) (h : y.slot.val ≤ k → y.slot.val = j.val) :
    d = if y.carry then false else y.value := by
  cases hx : x.carry
  · simp only [move,hx,Bool.false_eq_true,if_false] at e
    rw [e.2.1,e.2.2.1]
    split
    · rfl
    · rename_i g
      have z : x.slot.val ≠ 0 := fun a => g (decide_eq_true a)
      have m := e.2.2.2.1
      have u := h (by have := e.1; omega)
      exact (e.2.2.2.2.1.trans (e.2.2.2.2.2 (by omega))).symm
  · simp only [move,hx,if_true] at e
    rw [e.2.1]
    cases d
    · rfl
    · have m : y.slot.val = x.slot.val := by simpa using e.2.2.1
      have u := h (m ▸ e.1)
      simpa only [Bool.not_true,Bool.false_eq_true,if_false,if_pos (m.symm.trans u)]
        using e.2.2.2.2.symm

theorem tight_move {a b : Bool} {i l : ℕ} {s t : Tape}
    (h : (timer k).edge (snap k a i s) d (snap k b l t)) :
    Tight (timer k) (snap k a i s) d (snap k b l t) := by
  refine ⟨h,?_,?_⟩
  · intro e x g
    have hd := (out_digit (g (center k i)) (central k i a s)).trans
      (out_digit (h (center k i)) (central k i a s)).symm
    subst e
    exact ⟨rfl,funext (fun j => local_out (g j) (h j))⟩
  · intro e x g
    have hd := (in_digit (g (center k l)) (central k l b t)).trans
      (in_digit (h (center k l)) (central k l b t)).symm
    subst e
    exact ⟨rfl,funext (fun j => local_in (g j) (h j))⟩

end ClockTree

/-! ### Counter -/

namespace ClockTree

variable {k i : ℕ} {s : Tape}

def start (k : ℕ) := snap k false k (fun _ => false)
def finish (k : ℕ) := snap k true (k+1) (fun _ => false)

theorem first_block {x y : Cell k} {b : Bool} (h : move (Fin.last k) x b y)
    (a : y.carry = false) (e : y.slot.val = k) (f : y.value = false) : False := by
  have t := h.1
  cases hx : x.carry
  · simp only [move,hx,Bool.false_eq_true,if_false] at h
    have g : x.slot.val ≠ 0 := by
      intro z
      have q := h.2.2.1
      simp [a,z] at q
    have q := h.2.2.2.1
    omega
  · simp only [move,hx,if_true] at h
    cases b
    · exact Bool.false_ne_true (a.symm.trans h.2.1)
    · have q : y.slot.val = x.slot.val := by simpa using h.2.2.1
      have v : x.slot.val = (Fin.last k).val := q.symm.trans e
      exact Bool.false_ne_true (f.symm.trans (h.2.2.2.2.trans (if_pos v)))

theorem timer_ends (k : ℕ) : Ends (timer k) (start k) (finish k) := by
  constructor
  · intro j
    exact ⟨rfl,Nat.min_eq_left (by omega),rfl⟩
  · intro j
    exact ⟨rfl,min_self _⟩
  · intro x b j; trivial
  · intro x b y h a
    have q : (x (Fin.last k)).slot.val ≤ k := (h (Fin.last k)).1
    have e : (x (Fin.last k)).slot.val = k+1 := (a (Fin.last k)).2
    omega
  · intro x b y h a
    obtain ⟨q,r,t⟩ := a (Fin.last k)
    exact first_block (h (Fin.last k)) q r t

def setHigh (s : Tape) (i : ℕ) : Tape := fun j => if j = i then true else s j

def zeroThrough (i : ℕ) (s : Tape) := ∀ j, j ≤ i → s j = false

theorem reset (k : ℕ) (s : Tape) :
    Tight (timer k) (snap k false 0 s) false (snap k true 0 s) := by
  apply tight_move
  intro j
  simp [slotFrame,snap,move]

theorem down (hi : i+1 ≤ k) (hs : s i = false) :
    Tight (timer k) (snap k false (i+1) s) false (snap k false i s) := by
  apply tight_move
  intro j
  have ih : i+1 ≤ k+1 := by omega
  have it : i ≤ k+1 := by omega
  simp [slotFrame,snap,move,Nat.min_eq_left ih,Nat.min_eq_left it,hi]
  intro h
  rw [←h,hs]

theorem flip (hi : i ≤ k) (hs : s i = false) :
    Tight (timer k) (snap k true i s) true (snap k false i (setHigh s i)) := by
  apply tight_move
  intro j
  have it : i ≤ k+1 := by omega
  by_cases h : i = j.val
  · simp [slotFrame,snap,move,setHigh,Nat.min_eq_left it,hi,←h,hs]
  · simp [slotFrame,snap,move,setHigh,Nat.min_eq_left it,hi,h,Ne.symm h]

theorem advance (hi : i ≤ k) (hs : s i = false) :
    Tight (timer k) (snap k true i (setHigh s i)) false (snap k true (i+1) s) := by
  apply tight_move
  intro j
  have it : i ≤ k+1 := by omega
  by_cases h : i = j.val
  · simp [slotFrame,snap,move,setHigh,Nat.min_eq_left it,hi,←h,hs]
  · simp [slotFrame,snap,move,setHigh,Nat.min_eq_left it,hi,h,Ne.symm h]


def twice (v : Word) : Word := v ++ (true :: (v ++ [false]))

def journey : ℕ → Word
| 0 => twice [false]
| i+1 => twice (false :: journey i)

theorem doubled (hi : i ≤ k) (hs : s i = false) {w : Word}
    (a : Trail (timer k) (snap k false i s) w (snap k true i s))
    (b : Trail (timer k) (snap k false i (setHigh s i)) w (snap k true i (setHigh s i))) :
    Trail (timer k) (snap k false i s) (twice w) (snap k true (i+1) s) :=
  a.append (.cons (flip hi hs) (b.append (advance hi hs).one))

theorem excursion (hi : i ≤ k) (hs : zeroThrough i s) :
    Trail (timer k) (snap k false i s) (journey i) (snap k true (i+1) s) := by
  induction i generalizing s with
  | zero =>
    exact doubled hi (hs 0 le_rfl) (reset k _).one (reset k _).one
  | succ i ih =>
    apply doubled hi (hs (i+1) le_rfl) (w := false :: journey i)
    · exact .cons (down hi (hs i (by omega))) (ih (by omega) (fun j hj => hs j (by omega)))
    · have g : zeroThrough i (setHigh s (i+1)) := by
        intro j hj
        rw [setHigh,if_neg (show j ≠ i+1 by omega)]
        exact hs j (by omega)
      exact .cons (down hi (g i le_rfl)) (ih (by omega) g)

theorem clock_trail (k : ℕ) : Trail (timer k) (start k) (journey k) (finish k) :=
  excursion le_rfl (fun _ _ => rfl)

theorem clock_length (k : ℕ) : (journey k).length + 4 = 4 * 2^(k+1) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    simp only [journey,twice,List.length_append,List.length_cons,List.length_nil,pow_succ _ (i+1)]
    omega

theorem clock_exp (k : ℕ) : 2^k ≤ (journey k).length := by
  have h := clock_length k
  have g : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  rw [pow_succ] at h
  omega

end ClockTree

/-! ### Small -/

namespace ClockTree.BasisCase

def terminal (b : Bool) : Atom := if b then .last else .first

def tagged (D : Frame) (x : D.V) (b : Bool) : Prop := D.label x (.tag b)

inductive G (D : Frame) : D.V → Prop
| halt {x} (b : Bool) : D.label x (terminal b) → G D x
| join {x y z d e} :
    D.edge x d y → tagged D y false → G D y →
    D.edge x e z → tagged D z true → G D z → G D x

inductive Kind
| apex
| pass (a b : Bool)
| miss (i : Bool)
deriving DecidableEq

def failing : Kind → Prop
  | .miss _ => True
  | _ => False

def marks : Kind → Atom → Prop
  | .apex, _ => True
  | .pass a _, .tag false => a = true
  | .pass _ b, .tag true => b = true
  | .pass _ _, _ => True
  | .miss _, .tag _ => True
  | .miss _, _ => False

def admissible (u v : Kind) : Prop := v ≠ .apex ∧
  match u with
  | .apex => failing v
  | .pass _ _ => True
  | .miss i => failing v ∨ ¬ marks v (.tag i)

def N : Frame where
  V := Kind
  label := marks
  edge x _ y := admissible x y

def code : Kind → Fin 7
  | .apex => 0
  | .pass false false => 1
  | .pass false true => 2
  | .pass true false => 3
  | .pass true true => 4
  | .miss false => 5
  | .miss true => 6

theorem seven : Function.Bijective code := by
  let inv : Fin 7 → Kind := fun x => match x.val with
  | 0 => .apex
  | 1 => .pass false false
  | 2 => .pass false true
  | 3 => .pass true false
  | 4 => .pass true true
  | 5 => .miss false
  | _ => .miss true
  have left : Function.LeftInverse inv code := by
    intro x
    cases x with
    | apex => rfl
    | pass a b => cases a <;> cases b <;> rfl
    | miss a => cases a <;> rfl
  have right : Function.RightInverse inv code := by
    change ∀ x : Fin 7, code (inv x) = x
    decide
  exact ⟨left.injective,right.surjective⟩

theorem N_active : N.label Kind.apex .first := trivial

theorem valid {x : N.V} (h : G N x) : ¬failing x := by
  induction h with
  | halt b h =>
    change marks _ (terminal b) at h
    rename_i x
    cases x with
    | miss => cases b <;> exact False.elim h
    | _ => exact id
  | @join x y z d e hy ay _ hz az _ ly lz =>
    cases x with
    | miss a =>
      cases a
      · exact False.elim ((hy.2.resolve_left ly) ay)
      · exact False.elim ((hz.2.resolve_left lz) az)
    | _ => exact id

variable {D : Frame} {x y : D.V} {d : Bool}

def child (D : Frame) (x : D.V) (i : Bool) : Prop :=
  ∃ y d, D.edge x d y ∧ tagged D y i ∧ G D y

theorem missed (ng : ¬G D x) : ∃ i, ¬child D x i := by
  by_cases h : child D x false
  · obtain ⟨y,d,e,a,g⟩ := h
    refine ⟨true,?_⟩
    rintro ⟨z,f,l,b,u⟩
    exact ng (.join e a g l b u)
  · exact ⟨false,h⟩

open Classical in
noncomputable def kind (D : Frame) (x : D.V) : Kind :=
  if g : G D x then .pass (decide (tagged D x false)) (decide (tagged D x true))
  else .miss (missed g).choose

theorem not_apex (D : Frame) (x : D.V) : kind D x ≠ .apex := by
  unfold kind
  split <;> simp

theorem misses (g : ¬G D x) : failing (kind D x) := by
  rw [kind,dif_neg g]
  trivial

theorem present (g : G D x) (b : Bool) :
    marks (kind D x) (.tag b) ↔ tagged D x b := by
  rw [kind,dif_pos g]
  cases b <;> simp [marks]

theorem keep_mark {a : Atom} (h : D.label x a) : marks (kind D x) a := by
  cases a with
  | first =>
    have g : G D x := .halt false h
    rw [kind,dif_pos g]
    trivial
  | last =>
    have g : G D x := .halt true h
    rw [kind,dif_pos g]
    trivial
  | tag b =>
    by_cases g : G D x
    · exact (present g b).mpr h
    · rw [kind,dif_neg g]
      trivial

theorem keep_edge (h : D.edge x d y) : admissible (kind D x) (kind D y) := by
  refine ⟨not_apex D y,?_⟩
  by_cases g : G D x
  · rw [kind,dif_pos g]
    trivial
  · rw [kind,dif_neg g]
    by_cases b : G D y
    · right
      intro htag
      exact (missed g).choose_spec ⟨y,d,h,(present b _).mp htag,b⟩
    · left; exact misses b

theorem forced_step {t : Term} (h : Holds D t x) (hn : ¬Holds N t Kind.apex)
    (hr : ∀ {z d}, ¬ D.edge z d x) :
    ∃ y d, D.edge x d y ∧ G D y := by
  classical
  by_contra no
  let f : D.V → Kind := fun v => if v = x then .apex else kind D v
  have m : ∀ {v a}, D.label v a → N.label (f v) a := by
    intro v a ha
    by_cases e : v = x
    · rw [show f v = .apex from if_pos e]
      trivial
    · rw [show f v = kind D v from if_neg e]
      exact keep_mark ha
  have p : ∀ {v d w}, D.edge v d w → N.edge (f v) d (f w) := by
    intro v d w e
    have nc : w ≠ x := by
      rintro rfl
      exact hr e
    rw [show f w = kind D w from if_neg nc]
    by_cases q : v = x
    · subst v
      rw [show f x = .apex from if_pos rfl]
      exact ⟨not_apex D w,misses (fun g => no ⟨w,d,e,g⟩)⟩
    · rw [show f v = kind D v from if_neg q]
      exact keep_edge e
  let hom : Hom D N := ⟨f,m,p⟩
  have he := hom.holds t h
  rw [show hom.f x = Kind.apex from if_pos rfl] at he
  exact hn he

end ClockTree.BasisCase

/-! ### Forests -/

namespace ClockTree.BasisCase

def recode : Atom → Atom
  | .first => .last
  | a => a

def shift (D : Frame) : Frame where
  V := D.V
  edge := D.edge
  label x a := D.label x (recode a)

theorem shift_sim {D E : Frame} {r : D.V → E.V → Prop}
    (h : Sim D E r) : Sim (shift D) (shift E) r :=
  ⟨fun {_ _} q {a} ha => h.mark q (a:=recode a) ha,h.out,h.inn⟩

def seed (k : ℕ) := (journey k).tail

theorem head_step (k : ℕ) : journey k = false :: seed k := by
  cases k <;> rfl

theorem seed_length (k : ℕ) : (seed k).length + 5 = 4 * 2^(k+1) := by
  have h := clock_length k
  rw [head_step,List.length_cons] at h
  omega

theorem seed_exp (k : ℕ) : 2^k ≤ (seed k).length := by
  have h := seed_length k
  have g : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  rw [pow_succ] at h
  omega

def positive (k : ℕ) (t : Term) : Prop :=
  ∀ j : Bit k, Holds (shift (slotFrame j)) t (start k j)

def fits (k : ℕ) (t : Term) : Prop := positive k t ∧ ¬ Holds N t Kind.apex

theorem pos_line (k : ℕ) (t : Term) :
    positive k t ↔ Holds (shift line) t ([],false :: seed k) := by
  let H := timer_ends k
  have pos : cut (timer k) (start k) (finish k) (start k) ([],false :: seed k) := by
    rw [←head_step]
    exact ⟨.nil _,clock_trail k⟩
  have e : positive k t ↔ Holds (shift (timer k)) t (start k) :=
    (holds_pack (fun j => shift (slotFrame j)) t (start k)).symm
  exact e.trans ⟨(shift_sim H.forward).holds t pos,(shift_sim H.reverse).holds t pos⟩

abbrev Pattern := Word → Bool

def part (f : Pattern) (b : Bool) : Pattern := fun v => f (b::v)

def glue (f g : Pattern) : Pattern
  | [] => false
  | false::v => f v
  | true::v => g v

def body : Word → Pattern → Term
  | [], f => .mark (terminal (f []))
  | d::s, f =>
    .both (.out d (.both (.mark (.tag false)) (body s (part f false))))
      (.out d (.both (.mark (.tag true)) (body s (part f true))))

def member (s : Word) (f : Pattern) := Term.out false (body s f)

variable {D : Frame} {x : D.V} {p s : Word} {f : Pattern}

theorem establishes (h : Holds D (body s f) x) : G D x := by
  induction s generalizing x f with
  | nil => exact .halt (f []) h
  | cons d s ih =>
    obtain ⟨⟨y,e,a,l⟩,⟨z,g,b,r⟩⟩ := h
    exact .join e a (ih l) g b (ih r)

theorem member_rejects (s : Word) (f : Pattern) : ¬Holds N (member s f) Kind.apex := by
  rintro ⟨y,e,h⟩
  exact valid (establishes h) e.2

theorem body_on_line (p s : Word) (f : Pattern) : Holds (shift line) (body s f) (p,s) := by
  induction s generalizing p f with
  | nil =>
    cases g : f [] <;> simp only [body,Holds,g] <;> rfl
  | cons d s ih =>
    exact ⟨⟨(d::p,s),⟨rfl,rfl⟩,trivial,ih _ _⟩,
      ⟨(d::p,s),⟨rfl,rfl⟩,trivial,ih _ _⟩⟩

theorem member_fits (k : ℕ) (f : Pattern) : fits k (member (seed k) f) := by
  refine ⟨(pos_line _ _).mpr ?_,member_rejects _ _⟩
  exact ⟨([false],seed k),⟨rfl,rfl⟩,body_on_line _ _ _⟩

theorem pin {y : (pair (shift line) D).V} (h : G (pair (shift line) D) y) :
    ∃ f, Holds D (body y.1.2 f) y.2 := by
  induction h with
  | @halt y b hb =>
    have h0 : y.1.2 = [] := by cases b <;> exact hb.1
    rw [h0]
    exact ⟨fun _ => b,hb.2⟩
  | @join y z t d e hz az _ ht atag _ iz it =>
    obtain ⟨f,u⟩ := iz
    obtain ⟨g,v⟩ := it
    have eq : y.1.2 = d::z.1.2 := hz.1.1
    have eq' : y.1.2 = e::t.1.2 := ht.1.1
    obtain ⟨rfl,hq⟩ := List.cons.inj (eq.symm.trans eq')
    rw [eq]
    rw [←hq] at v
    exact ⟨glue f g,⟨_,hz.2,az.2,u⟩,⟨_,ht.2,atag.2,v⟩⟩

theorem local_cover {k : ℕ} {t : Term} (h : fits k t) (m : Holds D t x) :
    ∃ f, Holds D (member (seed k) f) x := by
  have q := (holds_pair t (A:=shift line) (B:=D) ([],false::seed k) x).mpr
    ⟨(pos_line _ _).mp h.1,m⟩
  have no : ∀ {z d}, ¬(pair (shift line) D).edge z d (([],false::seed k),x) := by
    intro z d he
    have e : ([] : Word) = d::z.1.1 := he.1.2
    contradiction
  obtain ⟨y,d,hy,hg⟩ := forced_step q h.2 no
  obtain ⟨f,v⟩ := pin hg
  have e : false :: seed k = d :: y.1.2 := hy.1.1
  obtain ⟨rfl,same⟩ := List.cons.inj e
  rw [←same] at v
  exact ⟨f,y.2,hy.2,v⟩

def implies (t u : Term) := ∀ D : Frame, ∀ x : D.V, Holds D t x → Holds D u x

theorem uniform_cover {k : ℕ} {t : Term} (h : fits k t) :
    ∃ f, implies t (member (seed k) f) := by
  by_contra no
  have bad : ∀ f, ∃ D : Frame, ∃ x : D.V, Holds D t x ∧ ¬Holds D (member (seed k) f) x := by
    intro f
    by_contra hn
    apply no
    refine ⟨f,?_⟩
    intro D x h
    exact Classical.byContradiction (fun e => hn ⟨D,x,h,e⟩)
  choose models pt ht hf using bad
  have hp := (holds_pack models t pt).mpr ht
  obtain ⟨f,hf'⟩ := local_cover h hp
  exact hf f ((holds_pack models _ pt).mp hf' f)

end ClockTree.BasisCase

/-! ### Names -/

namespace ClockTree.BasisCase

abbrev Name (n : ℕ) := {u : Word // u.length = n}

def named (n : ℕ) : (Fin n → Bool) ≃ Name n where
  toFun x := ⟨List.ofFn x,by simp⟩
  invFun u j := u.val[j.val]'(by have := u.property; omega)
  left_inv x := by
    funext i
    simp
  right_inv u := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [u.property]
    · intros
      simp

noncomputable instance addressType (n : ℕ) : Fintype (Name n) :=
  Fintype.ofEquiv _ (named n)

abbrev Palette (n : ℕ) := Name n → Bool

theorem card_names (n : ℕ) : Fintype.card (Name n) = 2^n := by
  rw [← Fintype.card_congr (named n)]
  simp

theorem card_palette (n : ℕ) : Fintype.card (Palette n) = 2^(2^n) := by
  simp [Palette,card_names]

def extractPat (n : ℕ) (f : Pattern) : Palette n := fun p => f p.val

def padded {n : ℕ} (g : Palette n) : Pattern :=
  fun p => if h : p.length = n then g ⟨p,h⟩ else false

theorem unpad {n : ℕ} (g : Palette n) (p : Name n) : padded g p.val = g p := by
  simp only [padded,dif_pos p.property]

theorem body_eq {s : Word} {f g : Pattern}
    (h : ∀ u : Word, u.length = s.length → f u = g u) : body s f = body s g := by
  induction s generalizing f g with
  | nil => rw [body,body,h [] rfl]
  | cons d s ih =>
    have i (b : Bool) : body s (part f b) = body s (part g b) := by
      apply ih
      intro u len
      exact h (b::u) (by simp [len])
    rw [body,body,i false,i true]

def candidate (k : ℕ) (g : Palette (seed k).length) := member (seed k) (padded g)

theorem representative {k : ℕ} {t : Term} (h : fits k t) :
    ∃ g, implies t (candidate k g) := by
  obtain ⟨f,hf⟩ := uniform_cover h
  let g := extractPat (seed k).length f
  have he : body (seed k) (padded g) = body (seed k) f := by
    apply body_eq
    intro p hp
    exact unpad g ⟨p,hp⟩
  refine ⟨g,?_⟩
  unfold candidate member
  rw [he]
  exact hf

abbrev Addr (n : ℕ) := {p : Word // p.length ≤ n}

theorem addr_finite (n : ℕ) : Finite (Addr n) := by
  let F : Addr n → Fin n → Option Bool := fun x i => x.val[i.val]?
  apply Finite.of_injective F
  intro p q h
  apply Subtype.ext
  apply List.ext_getElem?
  intro j
  by_cases e : j < n
  · exact congrFun h ⟨j,e⟩
  · have hp : p.val.length ≤ j := p.property.trans (le_of_not_gt e)
    have hq : q.val.length ≤ j := q.property.trans (le_of_not_gt e)
    rw [List.getElem?_eq_none hp,List.getElem?_eq_none hq]

end ClockTree.BasisCase

/-! ### Separate -/

namespace ClockTree.BasisCase

def demo (n : ℕ) (f : Pattern) : Frame where
  V := Option (Bool × Addr n)
  label x a :=
    match x, a with
    | none, _ => False
    | some (b,_), .tag i => b = i
    | some (_,z), .first => f z.val = false
    | some (_,z), .last => f z.val = true
  edge x _ y :=
    match x,y with
    | _, none => False
    | none, some (_,u) => u.val = []
    | some (_,v), some (b,u) => u.val = v.val ++ [b]

theorem demo_finite (n : ℕ) (f : Pattern) : Finite (demo n f).V := by
  have := addr_finite n
  change Finite (Option (Bool × Addr n))
  infer_instance

variable {n : ℕ} {f g : Pattern} {s : Word} {u : Addr n} {a b d : Bool}

theorem tagstep (e : (demo n f).edge (some (a,u)) d x)
    (h : (demo n f).label x (.tag b)) :
    ∃ v : Addr n, x = some (b,v) ∧ v.val = u.val ++ [b] := by
  cases x with
  | none => contradiction
  | some z =>
    obtain ⟨c,v⟩ := z
    have eq : c = b := h
    subst c
    exact ⟨v,rfl,e⟩

theorem body_demo (len : u.val.length + s.length = n) :
    Holds (demo n f) (body s g) (some (a,u)) ↔
      ∀ v : Word, v.length = s.length → g v = f (u.val ++ v) := by
  induction s generalizing a u g with
  | nil =>
    have he : Holds (demo n f) (body [] g) (some (a,u)) ↔ f u.val = g [] := by
      rw [body]
      cases g [] <;> rfl
    rw [he]
    constructor
    · intro h v hv
      have e : v = [] := List.length_eq_zero_iff.mp hv
      simpa only [e,List.append_nil] using h.symm
    · intro h
      simpa only [List.append_nil] using (h [] rfl).symm
  | cons d s ih =>
    have child (b : Bool) :
        Holds (demo n f) (.out d (.both (.mark (.tag b)) (body s (part g b)))) (some (a,u))
          ↔ ∀ v : Word, v.length = s.length → g (b :: v) = f (u.val ++ (b :: v)) := by
      have hlen : (u.val ++ [b]).length + s.length = n := by
        simp only [List.length_cons,List.length_append,List.length_nil] at len ⊢
        omega
      constructor
      · rintro ⟨x,e,ht,h⟩
        obtain ⟨v,rfl,hv⟩ := tagstep e ht
        have l : v.val.length + s.length = n := by rw [hv]; exact hlen
        intro z hz
        have h' := (ih l).mp h z hz
        simpa only [part,hv,List.append_assoc,List.cons_append,List.nil_append] using h'
      · intro h
        let v : Addr n := ⟨u.val ++ [b],by omega⟩
        refine ⟨some (b,v),rfl,rfl,(ih (u:=v) hlen).mpr ?_⟩
        intro z hz
        simpa only [v,part,List.append_assoc,List.cons_append,List.nil_append] using h z hz
    change (Holds (demo n f) (.out d (.both (.mark (.tag false)) (body s (part g false)))) (some (a,u)) ∧
      Holds (demo n f) (.out d (.both (.mark (.tag true)) (body s (part g true)))) (some (a,u))) ↔ _
    rw [child false,child true]
    constructor
    · rintro ⟨h0,h1⟩ v hv
      cases v with
      | nil => simp at hv
      | cons b v =>
        have h : v.length = s.length := Nat.succ.inj hv
        cases b
        · exact h0 v h
        · exact h1 v h
    · intro h
      exact ⟨fun v hv => h (false::v) (by simp [hv]),fun v hv => h (true::v) (by simp [hv])⟩

theorem member_demo (s : Word) (f g : Pattern) :
    Holds (demo s.length f) (member s g) none ↔
      ∀ v : Word, v.length = s.length → g v = f v := by
  constructor
  · rintro ⟨y,e,h⟩
    cases y with
    | none => contradiction
    | some a =>
      obtain ⟨b,u⟩ := a
      have eq : u.val = [] := e
      have hl : u.val.length + s.length = s.length := by simp [eq]
      intro z hz
      simpa only [eq,List.nil_append] using (body_demo hl).mp h z hz
  · intro h
    let u : Addr s.length := ⟨[],Nat.zero_le _⟩
    refine ⟨some (false,u),rfl,(body_demo (u:=u) (s:=s) (by simp [u])).mpr ?_⟩
    exact h

theorem diagonal (k : ℕ) (a b : Palette (seed k).length) :
    Holds (demo (seed k).length (padded a)) (candidate k b) none ↔ b = a := by
  unfold candidate
  rw [member_demo]
  constructor
  · intro h
    funext p
    exact (unpad b p).symm.trans ((h p.val p.property).trans (unpad a p))
  · rintro rfl v _
    rfl

end ClockTree.BasisCase

/-! ### Basis -/

namespace ClockTree.BasisCase

def subQ (t u : Term) :=
  ∀ D : Frame, Finite D.V → ∀ x : D.V, Holds D t x → Holds D u x

def IsBasis (k : ℕ) (B : Finset Term) :=
  (∀ t ∈ B, fits k t) ∧ ∀ t, fits k t → ∃ u ∈ B, subQ t u

def IsMinimal (k : ℕ) (B : Finset Term) :=
  IsBasis k B ∧ ∀ C : Finset Term, C ⊆ B → IsBasis k C → C = B

def IsMax (k : ℕ) (t : Term) : Prop :=
  fits k t ∧ ∀ u, fits k u → subQ t u → subQ u t

open Classical in
noncomputable def canonical (k : ℕ) :=
  Finset.univ.image (candidate k)

variable {k : ℕ} {t u v : Term} {B : Finset Term}

theorem weaken (h : implies t u) : subQ t u := fun D _ x => h D x

theorem trans (h : subQ t u) (g : subQ u v) : subQ t v := fun D hd x h0 =>
  g D hd x (h D hd x h0)

theorem separate {a b : Palette (seed k).length} (h : subQ (candidate k a) (candidate k b)) :
    a = b := by
  have e := h _ (demo_finite _ _) none ((diagonal k a a).mpr rfl)
  exact ((diagonal k a b).mp e).symm

theorem all_fit (k : ℕ) (a : Palette (seed k).length) : fits k (candidate k a) :=
  member_fits _ _

theorem canonical_basis (k : ℕ) : IsBasis k (canonical k) := by
  classical
  constructor
  · intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact all_fit _ _
  · intro t ht
    obtain ⟨a,h⟩ := representative ht
    exact ⟨_,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,weaken h⟩

theorem canonical_maximal (k : ℕ) (a : Palette (seed k).length) :
    IsMax k (candidate k a) := by
  refine ⟨all_fit _ _,?_⟩
  intro t ht h
  obtain ⟨b,hb⟩ := representative ht
  obtain rfl := separate (trans h (weaken hb))
  exact weaken hb

theorem max_representative (h : IsMax k t) :
    ∃! a, subQ t (candidate k a) ∧ subQ (candidate k a) t := by
  obtain ⟨a,g⟩ := representative h.1
  refine ⟨a,⟨weaken g,h.2 _ (all_fit k a) (weaken g)⟩,?_⟩
  intro b hb
  exact separate (trans hb.2 (weaken g))

theorem basis_choices (h : IsBasis k B) :
    ∃ pick : Palette (seed k).length → B,
    Function.Injective pick ∧ ∀ a, subQ (candidate k a) (pick a).val := by
  have sel : ∀ a, ∃ t : B, subQ (candidate k a) t.val := by
    intro a
    obtain ⟨u,hu,p⟩ := h.2 _ (all_fit k a)
    exact ⟨⟨u,hu⟩,p⟩
  choose pick hp using sel
  refine ⟨pick,?_,hp⟩
  intro a b e
  obtain ⟨c,g⟩ := representative (h.1 _ (pick a).property)
  have h' := hp b
  rw [←e] at h'
  exact (separate (trans (hp a) (weaken g))).trans (separate (trans h' (weaken g))).symm

def amount (k : ℕ) : ℕ := 2^(2^((seed k).length))

theorem palette_total (k : ℕ) : Fintype.card (Palette (seed k).length) = amount k :=
  card_palette _

theorem basis_lower (h : IsBasis k B) : amount k ≤ B.card := by
  obtain ⟨f,hf,_⟩ := basis_choices h
  have ineq := Fintype.card_le_of_injective f hf
  rw [palette_total,Fintype.card_coe] at ineq
  exact ineq

theorem minimal_card (h : IsMinimal k B) : B.card = amount k := by
  classical
  obtain ⟨f,_,hp⟩ := basis_choices h.1
  let C := Finset.univ.image (fun a => (f a).val)
  have sub : C ⊆ B := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact (f a).property
  have good : IsBasis k C := by
    refine ⟨fun t ht => h.1.1 t (sub ht),?_⟩
    intro t ht
    obtain ⟨a,g⟩ := representative ht
    exact ⟨(f a).val,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,trans (weaken g) (hp a)⟩
  have eq := h.2 C sub good
  apply Nat.le_antisymm _ (basis_lower h.1)
  rw [←eq,←palette_total]
  exact Finset.card_image_le.trans_eq Finset.card_univ

theorem canonical_size (k : ℕ) : (canonical k).card = amount k := by
  classical
  have hi : Function.Injective (candidate k) := by
    intro a b e
    apply separate (k:=k)
    rw [e]
    exact fun _ _ _ h => h
  rw [canonical,Finset.card_image_of_injective _ hi,Finset.card_univ,palette_total]

theorem canonical_minimal (k : ℕ) : IsMinimal k (canonical k) := by
  refine ⟨canonical_basis k,?_⟩
  intro C sub g
  apply Finset.eq_of_subset_of_card_le sub
  rw [canonical_size]
  exact basis_lower g

theorem triple (k : ℕ) :
    IsMinimal k (canonical k) ∧
    (canonical k).card = amount k ∧
    (∀ B, IsBasis k B → amount k ≤ B.card) ∧
    (∀ B, IsMinimal k B → B.card = amount k) ∧
    2^(2^(2^k)) ≤ amount k := by
  refine ⟨canonical_minimal k,canonical_size k,fun _ => basis_lower,fun _ => minimal_card,?_⟩
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (seed_exp k))

end ClockTree.BasisCase

/-! ### Graph -/

namespace ClockTree.BasisCase

structure Marked where
  db : Frame
  mark : db.V → Prop

def Maps (X Y : Marked) :=
  ∃ f : Hom X.db Y.db, ∀ x, X.mark x → Y.mark (f.f x)

def sat (t : Term) (Y : Marked) :=
  ∃ y, Y.mark y ∧ Holds Y.db t y

def pointed (D : Frame) (x : D.V) : Marked := ⟨D,fun y => y=x⟩

def positiveAt {k : ℕ} (j : Bit k) := pointed (shift (slotFrame j)) (start k j)
def negativeAt := pointed N Kind.apex

def GraphFit (k : ℕ) (X : Marked) :=
  (∀ j : Bit k, Maps X (positiveAt j)) ∧ ¬Maps X negativeAt

variable {k : ℕ} {X Y : Marked} {D : Frame} {x : D.V} {s : Word}

theorem graph_step (no : ¬Maps X negativeAt)
    (hr : ∀ {x y d}, X.db.edge x d y → ¬X.mark y) :
    ∃ x, X.mark x ∧ ∃ y d, X.db.edge x d y ∧ G X.db y := by
  classical
  by_contra neg
  let f : X.db.V → Kind := fun v => if X.mark v then .apex else kind X.db v
  have m : ∀ {v a}, X.db.label v a → N.label (f v) a := by
    intro v a ha
    by_cases e : X.mark v
    · rw [show f v = .apex from if_pos e]
      trivial
    · rw [show f v = kind X.db v from if_neg e]
      exact keep_mark ha
  have p : ∀ {v d w}, X.db.edge v d w → N.edge (f v) d (f w) := by
    intro v d w e
    rw [show f w = kind X.db w from if_neg (hr e)]
    by_cases q : X.mark v
    · rw [show f v = .apex from if_pos q]
      exact ⟨not_apex X.db w,misses (fun g => neg ⟨v,q,w,d,e,g⟩)⟩
    · rw [show f v = kind X.db v from if_neg q]
      exact keep_edge e
  exact no ⟨⟨f,m,p⟩,fun v hv => show f v = .apex from if_pos hv⟩

theorem trace_pin (u : Hom D (shift (timer k))) (h : G D x)
    (path : Trail (timer k) (u.f x) s (finish k)) : ∃ g, Holds D (body s g) x := by
  induction h generalizing s with
  | @halt x b hb =>
    cases s with
    | nil => exact ⟨fun _ => b,hb⟩
    | cons d s =>
      obtain ⟨y,e,_⟩ := path.pop
      have endmark : (timer k).label (u.f x) .last := by
        cases b <;> exact u.mark hb
      exact False.elim ((timer_ends k).nolast e.edge endmark)
  | @join x y z d e ey ay _ ez az _ iy iz =>
    cases s with
    | nil =>
      have endmark : (timer k).label (u.f x) .last := by
        rw [path.zero]
        exact (timer_ends k).lst
      exact False.elim ((timer_ends k).nolast (u.edge ey) endmark)
    | cons b s =>
      obtain ⟨v,hv,q⟩ := path.pop
      obtain ⟨rfl,he⟩ := hv.out (u.edge ey)
      obtain ⟨rfl,hf⟩ := hv.out (u.edge ez)
      obtain ⟨a,ha⟩ := iy (s:=s) (by rw [he]; exact q)
      obtain ⟨b,hb⟩ := iz (s:=s) (by rw [hf]; exact q)
      exact ⟨glue a b,⟨_,ey,ay,ha⟩,⟨_,ez,az,hb⟩⟩

theorem to_timer (h : GraphFit k X) :
    ∃ u : Hom X.db (shift (timer k)), ∀ x, X.mark x → u.f x = start k := by
  choose proj hp using h.1
  let u : Hom X.db (shift (timer k)) := {
    f := fun x j => (proj j).f x
    edge := by intro x d y e j; exact (proj j).edge e
    mark := by intro x a m j; exact (proj j).mark m
  }
  exact ⟨u,fun x hx => funext (fun j => hp j x hx)⟩

theorem graph_hit (h : GraphFit k X) :
    ∃ a, sat (candidate k a) X := by
  obtain ⟨u,hp⟩ := to_timer h
  have first : ∀ {x y d}, X.db.edge x d y → ¬X.mark y := by
    intro x y d e y0
    apply (timer_ends k).nofirst (u.edge e)
    rw [hp y y0]
    exact (timer_ends k).fst
  obtain ⟨x,hx,y,d,e,g⟩ := graph_step h.2 first
  have tr := clock_trail k
  rw [head_step] at tr
  obtain ⟨v,edge,rest⟩ := tr.pop
  have step : (timer k).edge (start k) d (u.f y) := by
    rw [←hp x hx]
    exact u.edge e
  obtain ⟨rfl,rfl⟩ := edge.out step
  obtain ⟨f,hf⟩ := trace_pin u g rest
  let a := extractPat (seed k).length f
  have he : body (seed k) (padded a) = body (seed k) f := by
    apply body_eq
    intro p lp
    exact unpad a ⟨p,lp⟩
  refine ⟨a,x,hx,y,e,?_⟩
  rw [he]
  exact hf

theorem graph_cover (h : GraphFit k X) :
    ∃ a, ∀ Y : Marked, Maps X Y → sat (candidate k a) Y := by
  obtain ⟨a,x,hx,hit⟩ := graph_hit h
  refine ⟨a,?_⟩
  rintro Y ⟨p,hp⟩
  exact ⟨p.f x,hp x hx,p.holds _ hit⟩

def sample (k : ℕ) (a : Palette (seed k).length) :=
  pointed (demo (seed k).length (padded a)) none

theorem sample_exact (k : ℕ) (a b : Palette (seed k).length) :
    sat (candidate k b) (sample k a) ↔ b = a := by
  refine ⟨?_,fun h => ⟨none,rfl,(diagonal k a b).mpr h⟩⟩
  rintro ⟨z,hz,h⟩
  have e : z = none := hz
  subst z
  exact (diagonal k a b).mp h

theorem graph_lower {I : Type*} [Fintype I] (fam : I → Marked)
    (h : ∀ i, GraphFit k (fam i))
    (cv : ∀ a, ∃ i, Maps (fam i) (sample k a)) :
    amount k ≤ Fintype.card I := by
  choose pick hp using cv
  have hi : Function.Injective pick := by
    intro a b e
    obtain ⟨c,hc⟩ := graph_cover (h (pick a))
    have h' := hp b
    rw [←e] at h'
    exact ((sample_exact _ a _).mp (hc _ (hp a))).symm.trans ((sample_exact _ b _).mp (hc _ h'))
  rw [← palette_total k]
  exact Fintype.card_le_of_injective _ hi

end ClockTree.BasisCase

/-! ### Deck -/

namespace ClockTree.BasisCase

structure Deck where
  db : Frame
  pt : db.V
  fin : Finite db.V

def Realizes (T : Deck) (D : Frame) (x : D.V) :=
  ∃ h : Hom T.db D, h.f T.pt = x

def fork {I : Type} [Finite I] (d : Bool) (t : I → Deck) (p : I → Atom → Prop) : Deck where
  db := {
    V := Option ((i : I) × (t i).db.V)
    label v a := ∃ i z, v = some ⟨i,z⟩ ∧ ((t i).db.label z a ∨ (z = (t i).pt ∧ p i a))
    edge u b v := (u = none ∧ b = d ∧ ∃ i, v = some ⟨i,(t i).pt⟩) ∨
      ∃ i x y, u = some ⟨i,x⟩ ∧ v = some ⟨i,y⟩ ∧ (t i).db.edge x b y
  }
  pt := none
  fin := by
    let : Fintype I := Fintype.ofFinite I
    let : ∀ i, Fintype (t i).db.V := fun i => @Fintype.ofFinite _ (t i).fin
    change Finite (Option ((i : I) × (t i).db.V))
    exact Finite.of_fintype _

theorem fork_realizes {I : Type} [Finite I] (d : Bool) (t : I → Deck)
    (p : I → Atom → Prop) (D : Frame) (x : D.V) :
    Realizes (fork d t p) D x ↔
      ∀ i, ∃ y, D.edge x d y ∧ (∀ a, p i a → D.label y a) ∧ Realizes (t i) D y := by
  constructor
  · rintro ⟨f,rfl⟩ i
    let h : Hom (t i).db D := {
      f := fun z => f.f (some ⟨i,z⟩)
      mark := by intro z a g; exact f.mark ⟨i,z,rfl,.inl g⟩
      edge := by intro u c v g; exact f.edge (.inr ⟨i,u,v,rfl,rfl,g⟩)
    }
    exact ⟨h.f (t i).pt,f.edge (.inl ⟨rfl,rfl,i,rfl⟩),
      fun _ h0 => f.mark ⟨i,(t i).pt,rfl,.inr ⟨rfl,h0⟩⟩,h,rfl⟩
  · intro h
    choose y arc lab hyp using h
    choose g hg using hyp
    let F : (fork d t p).db.V → D.V
      | none => x
      | some ⟨i,v⟩ => (g i).f v
    refine ⟨⟨F,?_,?_⟩,rfl⟩
    · rintro _ a ⟨i,z,rfl,hm|⟨rfl,hp⟩⟩
      · exact (g i).mark hm
      · change D.label ((g i).f (t i).pt) a
        rw [hg]
        exact lab i a hp
    · rintro u b v (⟨rfl,rfl,i,rfl⟩|⟨i,z,w,rfl,rfl,he⟩)
      · change D.edge x b ((g i).f (t i).pt)
        rw [hg]
        exact arc i
      · exact (g i).edge he

def leaf (b : Bool) : Deck where
  db := ⟨Unit,fun _ a => a = terminal b,fun _ _ _ => False⟩
  pt := ()
  fin := inferInstanceAs (Finite Unit)

theorem leaf_realizes (b : Bool) (D : Frame) (x : D.V) :
    Realizes (leaf b) D x ↔ D.label x (terminal b) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact f.mark (x:=(leaf b).pt) rfl
  · intro h
    refine ⟨⟨fun _ => x,?_,?_⟩,rfl⟩
    · intro u a g
      change a = terminal b at g
      subst a
      exact h
    · intros _ _ _ e; exact False.elim e

def tree : Word → Pattern → Deck
| [], f => leaf (f [])
| d::s, f => fork d (fun b => tree s (part f b)) (fun b a => a = .tag b)

theorem tree_realizes (s : Word) (f : Pattern) (D : Frame) (x : D.V) :
    Realizes (tree s f) D x ↔ Holds D (body s f) x := by
  induction s generalizing f x with
  | nil => exact leaf_realizes _ _ _
  | cons d s ih =>
    rw [tree,fork_realizes]
    constructor
    · intro h
      obtain ⟨y,a,b,c⟩ := h false
      obtain ⟨z,u,v,w⟩ := h true
      exact ⟨⟨y,a,b _ rfl,(ih _ _).mp c⟩,⟨z,u,v _ rfl,(ih _ _).mp w⟩⟩
    · rintro ⟨⟨y,a,b,c⟩,⟨z,u,v,w⟩⟩ i
      cases i
      · exact ⟨y,a,by rintro _ rfl; exact b,(ih _ _).mpr c⟩
      · exact ⟨z,u,by rintro _ rfl; exact v,(ih _ _).mpr w⟩

def full (k : ℕ) (a : Palette (seed k).length) : Deck :=
  fork false (fun _ : Unit => tree (seed k) (padded a)) (fun _ _ => False)

theorem full_realizes (k : ℕ) (a : Palette (seed k).length) (D : Frame) (x : D.V) :
    Realizes (full k a) D x ↔ Holds D (candidate k a) x := by
  rw [full,fork_realizes]
  constructor
  · intro p
    obtain ⟨y,e,_,h⟩ := p ()
    exact ⟨y,e,(tree_realizes _ _ _ _).mp h⟩
  · rintro ⟨y,e,h⟩ _
    exact ⟨y,e,fun _ => False.elim,(tree_realizes _ _ _ _).mpr h⟩

def treeQuery (k : ℕ) (a : Palette (seed k).length) :=
  pointed (full k a).db (full k a).pt

theorem treeQuery_maps (k : ℕ) (a : Palette (seed k).length) (Y : Marked) :
    Maps (treeQuery k a) Y ↔ sat (candidate k a) Y := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,h (full k a).pt rfl,(full_realizes _ _ _ _).mp ⟨f,rfl⟩⟩
  · rintro ⟨x,m,e⟩
    obtain ⟨f,h⟩ := (full_realizes _ _ _ _).mpr e
    refine ⟨f,?_⟩
    intro y hy
    change y = (full k a).pt at hy
    rw [hy,h]
    exact m

theorem treeQuery_fits (k : ℕ) (a : Palette (seed k).length) :
    GraphFit k (treeQuery k a) := by
  have f := all_fit k a
  constructor
  · exact fun j => (treeQuery_maps _ _ _).mpr ⟨_,rfl,f.1 j⟩
  · intro u
    obtain ⟨x,h,e⟩ := (treeQuery_maps _ _ _).mp u
    change x = Kind.apex at h
    subst x
    exact f.2 e

end ClockTree.BasisCase

/-! ### General -/

namespace ClockTree.BasisCase

def included (D : Marked → Prop) (X Y : Marked) :=
  ∀ Z, D Z → Maps X Z → Maps Y Z

def Cover (k : ℕ) (Q D : Marked → Prop) (B : Finset Marked) :=
  (∀ X ∈ B, Q X ∧ GraphFit k X) ∧
  ∀ X, Q X → GraphFit k X → ∃ Y ∈ B, included D X Y

def Irredundant (k : ℕ) (Q D : Marked → Prop) (B : Finset Marked) :=
  Cover k Q D B ∧ ∀ C : Finset Marked, C ⊆ B → Cover k Q D C → C = B

open Classical in
noncomputable def forest (k : ℕ) := Finset.univ.image (treeQuery k)

def Capacity (k : ℕ) (Q D : Marked → Prop) : Prop :=
  Irredundant k Q D (forest k) ∧ (forest k).card = amount k ∧
  (∀ B, Cover k Q D B → amount k ≤ B.card) ∧
  (∀ B, Irredundant k Q D B → B.card = amount k)

variable {k : ℕ} {Q D : Marked → Prop} {B : Finset Marked} {X Y Z : Marked}

theorem included_trans (g : included D X Y) (h : included D Y Z) :
    included D X Z := fun W p q => h W p (g W p q)

theorem graph_dominates (h : GraphFit k X) :
    ∃ a, included D X (treeQuery k a) := by
  obtain ⟨a,t⟩ := graph_cover h
  exact ⟨a,fun Y _ u => (treeQuery_maps k a Y).mpr (t Y u)⟩

theorem graph_upper (hQ : ∀ a, Q (treeQuery k a)) : Cover k Q D (forest k) := by
  classical
  constructor
  · intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hQ a,treeQuery_fits k a⟩
  · intro X _ h
    obtain ⟨a,p⟩ := graph_dominates (D:=D) h
    exact ⟨_,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,p⟩

theorem graph_bound (hQ : ∀ a, Q (treeQuery k a)) (hD : ∀ a, D (sample k a))
    (h : Cover k Q D B) : amount k ≤ B.card := by
  classical
  have p : ∀ a, ∃ i : B, Maps i.val (sample k a) := by
    intro a
    obtain ⟨t,ht,hits⟩ := h.2 _ (hQ a) (treeQuery_fits k a)
    exact ⟨⟨t,ht⟩,hits _ (hD a) ((treeQuery_maps _ _ _).mpr
      ((sample_exact k a a).mpr rfl))⟩
  have e := graph_lower (fun i : B => i.val) (fun i => (h.1 _ i.property).2) p
  rwa [Fintype.card_coe] at e

theorem graph_tight (hQ : ∀ a, Q (treeQuery k a)) (hD : ∀ a, D (sample k a))
    (h : Irredundant k Q D B) : B.card = amount k := by
  classical
  have p : ∀ a, ∃ i : B, included D (treeQuery k a) i.val := by
    intro a
    obtain ⟨u,hu,e⟩ := h.1.2 _ (hQ a) (treeQuery_fits k a)
    exact ⟨⟨u,hu⟩,e⟩
  choose f hf using p
  let C := Finset.univ.image (fun a => (f a).val)
  have sub : C ⊆ B := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact (f a).property
  have hc : Cover k Q D C := by
    refine ⟨fun t ht => h.1.1 _ (sub ht),?_⟩
    intro X _ hX
    obtain ⟨a,ha⟩ := graph_dominates (D:=D) hX
    exact ⟨(f a).val,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,included_trans ha (hf a)⟩
  have eq := h.2 C sub hc
  apply Nat.le_antisymm _ (graph_bound hQ hD h.1)
  rw [←eq,←palette_total]
  exact Finset.card_image_le.trans_eq Finset.card_univ

theorem graph_capacity (hQ : ∀ a, Q (treeQuery k a)) (hD : ∀ a, D (sample k a)) :
    Capacity k Q D := by
  classical
  have h : Cover k Q D (forest k) := graph_upper hQ
  have eq : (forest k).card = amount k := by
    apply Nat.le_antisymm _ (graph_bound hQ hD h)
    rw [←palette_total]
    exact Finset.card_image_le.trans_eq Finset.card_univ
  refine ⟨⟨h,?_⟩,eq,fun _ => graph_bound hQ hD,fun _ => graph_tight hQ hD⟩
  intro C sub g
  apply Finset.eq_of_subset_of_card_le sub
  rw [eq]
  exact graph_bound hQ hD g

def boolean (X : Marked) := Finite X.db.V
def unary (X : Marked) := Finite X.db.V ∧ ∃! x, X.mark x

theorem boolean_exact (k : ℕ) : Capacity k boolean boolean :=
  graph_capacity (fun a => (full k a).fin) (fun _ => demo_finite _ _)

theorem unary_exact (k : ℕ) : Capacity k unary unary :=
  graph_capacity (fun a => ⟨(full k a).fin,(full k a).pt,rfl,fun _ h => h⟩)
    (fun _ => ⟨demo_finite _ _,none,rfl,fun _ h => h⟩)

end ClockTree.BasisCase

/-! ### Budget -/

namespace ClockTree.BasisCase

variable {k : ℕ}

def CellName (k : ℕ) : Cell k ≃ Bool × Fin (k+2) × Bool where
  toFun x := (x.carry,x.slot,x.value)
  invFun v := ⟨v.1,v.2.1,v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def AtomName : Atom ≃ Bool ⊕ Bool where
  toFun
    | .first => .inl false
    | .last => .inl true
    | .tag b => .inr b
  invFun
    | .inl b => terminal b
    | .inr b => .tag b
  left_inv a := by cases a <;> rfl
  right_inv b := by
    cases b with
    | inl i => cases i <;> rfl
    | inr i => rfl

abbrev Upos (k : ℕ) :=
  {u : Bit k × Cell k × Atom // (shift (slotFrame u.1)).label u.2.1 u.2.2}

abbrev Bpos (k : ℕ) :=
  {u : Bit k × Cell k × Bool × Cell k // move u.1 u.2.1 u.2.2.1 u.2.2.2}

abbrev Urow (k : ℕ) := Bit k × ((Bool × Bool) ⊕ (Cell k × Bool))

def ucode : Urow k → Upos k
  | (j,.inl (z,b)) =>
    ⟨(j,⟨true,Fin.last (k+1),z⟩,terminal b),by cases b <;> exact ⟨rfl,rfl⟩⟩
  | (j,.inr (x,b)) => ⟨(j,x,.tag b),trivial⟩

theorem ushape {j : Bit k} {x : Cell k} {b : Bool}
    (h : (shift (slotFrame j)).label x (terminal b)) :
    x = ⟨true,Fin.last (k+1),x.value⟩ := by
  have e : x.carry = true ∧ x.slot.val = k+1 := by cases b <;> exact h
  exact cell_eq e.1 e.2 rfl

theorem ubij (k : ℕ) : Function.Bijective (@ucode k) := by
  let inverse : Upos k → Urow k := fun u =>
    (u.val.1, match AtomName u.val.2.2 with
    | .inl b => .inl (u.val.2.1.value,b)
    | .inr b => .inr (u.val.2.1,b))
  have l : Function.LeftInverse inverse (@ucode k) := by
    rintro ⟨j,⟨z,b⟩|⟨x,b⟩⟩
    · cases b <;> rfl
    · rfl
  have r : Function.RightInverse inverse (@ucode k) := by
    rintro ⟨⟨j,x,_|_|b⟩,h⟩
    · have e := ushape (j:=j) (x:=x) (b:=false) h
      exact Subtype.ext (congrArg (fun y => (j,y,Atom.first)) e.symm)
    · have e := ushape (j:=j) (x:=x) (b:=true) h
      exact Subtype.ext (congrArg (fun y => (j,y,Atom.last)) e.symm)
    · rfl
  exact ⟨l.injective,r.surjective⟩

theorem unary_count (k : ℕ) : Nat.card (Upos k) = (k+1)*(8*(k+2)+4) := by
  let : Finite (Cell k) := Finite.of_injective _ (CellName k).injective
  rw [←Nat.card_congr (Equiv.ofBijective _ (ubij k)),Nat.card_prod,Nat.card_sum,
    Nat.card_prod,Nat.card_prod,Nat.card_congr (CellName k),Nat.card_prod,Nat.card_prod]
  simp only [Bit,Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_bool]
  ring

abbrev Row (k : ℕ) := Bit k × Bit k × (Bool ⊕ (Bool × Bool))

def source : Row k → Cell k
  | (_,i,.inl z) => ⟨false, i.castSucc, z⟩
  | (_,i,.inr (z,_)) => ⟨true, i.castSucc, z⟩

def digit : Row k → Bool
  | (_,_,.inl _) => false
  | (_,_,.inr (_,d)) => d

def enabled (r : Row k) := ∃ y, move r.1 (source r) (digit r) y

def brow (u : Bpos k) : Row k :=
  let x := u.val.2.1
  (u.val.1,⟨x.slot.val, Nat.lt_succ_of_le u.property.1⟩,
    if x.carry then .inr (x.value,u.val.2.2.1) else .inl x.value)

theorem recover (u : Bpos k) : source (brow u) = u.val.2.1 ∧ digit (brow u) = u.val.2.2.1 := by
  obtain ⟨⟨j,⟨c,i,z⟩,d,y⟩,h⟩ := u
  cases c
  · exact ⟨rfl,h.2.1.symm⟩
  · exact ⟨rfl,rfl⟩

theorem row_present (u : Bpos k) : enabled (brow u) := by
  refine ⟨u.val.2.2.2,?_⟩
  rw [(recover u).1,(recover u).2]
  exact u.property

def entry (u : Bpos k) : {r : Row k // enabled r} := ⟨brow u, row_present u⟩

theorem entry_bij (k : ℕ) : Function.Bijective (@entry k) := by
  constructor
  · intro u v e
    have h : brow u = brow v := congrArg Subtype.val e
    have j : u.val.1 = v.val.1 := congrArg (fun a : Row k => a.1) h
    have a := (recover u).1.symm.trans ((congrArg source h).trans (recover v).1)
    have b := (recover u).2.symm.trans ((congrArg digit h).trans (recover v).2)
    have g := u.property
    rw [j,a,b] at g
    exact Subtype.ext (Prod.ext j (Prod.ext a (Prod.ext b (local_out g v.property))))
  · rintro ⟨⟨j,i,z|⟨z,d⟩⟩,y,h⟩
    · exact ⟨⟨(j,⟨false,i.castSucc,z⟩,false,y),h⟩,rfl⟩
    · exact ⟨⟨(j,⟨true,i.castSucc,z⟩,d,y),h⟩,rfl⟩

theorem can_return (j i : Bit k) (z : Bool) :
    enabled (j,i,.inl z) ↔ (i.val = j.val+1 → z = false) := by
  constructor
  · rintro ⟨y,h⟩
    exact h.2.2.2.2.2
  · intro h
    exact ⟨⟨decide (i.val=0),⟨i.val-1,by omega⟩,z⟩,
      Nat.le_of_lt_succ i.isLt,rfl,rfl,rfl,rfl,h⟩

theorem can_carry (j i : Bit k) (z d : Bool) :
    enabled (j,i,.inr (z,d)) ↔ (i.val = j.val → z = !d) := by
  constructor
  · rintro ⟨y,h⟩
    exact h.2.2.2.1
  · intro h
    exact ⟨⟨!d,⟨i.val+(if d then 0 else 1),by split <;> omega⟩,
      if i.val=j.val then d else z⟩,Nat.le_of_lt_succ i.isLt,rfl,rfl,h,rfl⟩

abbrev Gap (k : ℕ) := Fin k ⊕ (Bit k × Bool)

def gap : Gap k → Row k
  | .inl i => (i.castSucc,i.succ,.inl true)
  | .inr (j,d) => (j,j,.inr (d,d))

theorem disabled (x : Gap k) : ¬enabled (gap x) := by
  obtain i|⟨j,b⟩ := x
  · rw [gap,can_return]
    exact fun h => Bool.noConfusion (h rfl)
  · rw [gap,can_carry]
    cases b <;> exact fun h => Bool.noConfusion (h rfl)

def missing (x : Gap k) : {r : Row k // ¬enabled r} := ⟨gap x,disabled x⟩

theorem missing_bij (k : ℕ) : Function.Bijective (@missing k) := by
  constructor
  · intro u v e
    have h : gap u = gap v := congrArg Subtype.val e
    rcases u with i|⟨j,d⟩ <;> rcases v with x|⟨z,b⟩ <;> simp_all [gap]
  · rintro ⟨⟨j,i,z|⟨z,d⟩⟩,h⟩
    · rw [can_return,Classical.not_imp] at h
      have e : z = true := Bool.eq_true_of_not_eq_false h.2
      let t : Fin k := ⟨j.val,by omega⟩
      exact ⟨.inl t,Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext h.1.symm)
        (congrArg Sum.inl e.symm)))⟩
    · rw [can_carry,Classical.not_imp] at h
      have e : z = d := by cases z <;> cases d <;> simp_all
      exact ⟨.inr (j,d),Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext h.1.symm)
        (congrArg (fun v => Sum.inr (v,d)) e.symm)))⟩

theorem binary_count (k : ℕ) :
    Nat.card (Bpos k) + (k + (k+1)*2) = (k+1)*(k+1)*6 := by
  classical
  have h : Nat.card (Bpos k) + Nat.card (Gap k) = Nat.card (Row k) := by
    rw [Nat.card_congr (Equiv.ofBijective _ (entry_bij k)),
      Nat.card_congr (Equiv.ofBijective _ (missing_bij k)), ←Nat.card_sum,
      Nat.card_congr (Equiv.sumCompl _)]
  simp only [Gap,Row,Bit,Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool] at h
  rw [h]
  ring

def states : Fin 7 ≃ Kind where
  toFun x := match x.val with
    | 0 => .apex
    | 1 => .pass false false
    | 2 => .pass false true
    | 3 => .pass true false
    | 4 => .pass true true
    | 5 => .miss false
    | _ => .miss true
  invFun := code
  left_inv := by decide
  right_inv := by
    intro x
    cases x with
    | apex => rfl
    | pass a b => cases a <;> cases b <;> rfl
    | miss a => cases a <;> rfl

abbrev Uneg := {u : Kind × Atom // marks u.1 u.2}
abbrev Bneg := {u : Kind × Bool × Kind // admissible u.1 u.2.2}

def decMark (x : Kind) (a : Atom) : Decidable (marks x a) := by
  cases x <;> cases a <;> try rename_i b; cases b
  all_goals unfold marks; infer_instance

def decArc (x y : Kind) : Decidable (admissible x y) := by
  cases x with
  | apex => cases y <;> unfold admissible failing <;> infer_instance
  | pass a b => unfold admissible; infer_instance
  | miss i => cases i <;> cases y <;> unfold admissible failing marks <;> infer_instance

theorem neg_unary_count : Nat.card Uneg = 20 := by
  let : Fintype Atom := Fintype.ofEquiv _ AtomName.symm
  let : Fintype Kind := Fintype.ofEquiv _ states
  let : DecidablePred (fun u : Kind × Atom => marks u.1 u.2) :=
    fun u => decMark u.1 u.2
  rw [Nat.card_eq_fintype_card]
  decide

theorem neg_binary_count : Nat.card Bneg = 68 := by
  let : Fintype Kind := Fintype.ofEquiv _ states
  let : DecidablePred (fun u : Kind × Bool × Kind => admissible u.1 u.2.2) :=
    fun u => decArc u.1 u.2.2
  rw [Nat.card_eq_fintype_card]
  decide

noncomputable def facts (k : ℕ) := Nat.card (Upos k) + Nat.card (Bpos k) + Nat.card Uneg + Nat.card Bneg

theorem fact_count (k : ℕ) : facts k = 14*k^2 + 37*k + 112 := by
  rw [facts,unary_count,neg_unary_count,neg_binary_count]
  have e := binary_count k
  apply Nat.add_right_cancel (m := k+(k+1)*2)
  calc
    _ = (k+1)*(8*(k+2)+4) + (Nat.card (Bpos k) + (k+(k+1)*2)) + 20 + 68 := by ring
    _ = _ := by rw [e]; ring

theorem count_with_root (k : ℕ) :
    facts k + Nat.card (Bit k) + 1 = 14*k^2 + 38*k + 114 := by
  rw [fact_count,Nat.card_eq_fintype_card,Fintype.card_fin]
  ring

theorem conclusion (k : ℕ) :
    facts k = 14*k^2 + 37*k + 112 ∧
    facts k + Nat.card (Bit k) + 1 = 14*k^2 + 38*k + 114 ∧
    amount k = 2^(2^(8*2^k - 5)) ∧
    IsMinimal k (canonical k) ∧ (canonical k).card = amount k ∧
    (∀ B, IsBasis k B → amount k ≤ B.card) ∧
    (∀ B, IsMinimal k B → B.card = amount k) ∧
    Capacity k unary unary ∧ Capacity k boolean boolean := by
  have l := seed_length k
  rw [pow_succ] at l
  have len : (seed k).length = 8*2^k - 5 := by omega
  obtain ⟨h,e,g,t,_⟩ := triple k
  exact ⟨fact_count k,count_with_root k,by rw [amount,len],h,e,g,t,unary_exact k,boolean_exact k⟩

end ClockTree.BasisCase

#print axioms ClockTree.Sim.holds
#print axioms ClockTree.Hom.holds
#print axioms ClockTree.holds_pair
#print axioms ClockTree.holds_pack
#print axioms ClockTree.Tight.rev
#print axioms ClockTree.Trail.append
#print axioms ClockTree.Tight.one
#print axioms ClockTree.Trail.zero
#print axioms ClockTree.Trail.pop
#print axioms ClockTree.Ends.forward
#print axioms ClockTree.Ends.reverse
#print axioms ClockTree.trace_equiv
#print axioms ClockTree.cell_eq
#print axioms ClockTree.cell_card
#print axioms ClockTree.central
#print axioms ClockTree.local_out
#print axioms ClockTree.local_in
#print axioms ClockTree.out_digit
#print axioms ClockTree.in_digit
#print axioms ClockTree.tight_move
#print axioms ClockTree.first_block
#print axioms ClockTree.timer_ends
#print axioms ClockTree.reset
#print axioms ClockTree.down
#print axioms ClockTree.flip
#print axioms ClockTree.advance
#print axioms ClockTree.doubled
#print axioms ClockTree.excursion
#print axioms ClockTree.clock_trail
#print axioms ClockTree.clock_length
#print axioms ClockTree.clock_exp
#print axioms ClockTree.BasisCase.seven
#print axioms ClockTree.BasisCase.N_active
#print axioms ClockTree.BasisCase.valid
#print axioms ClockTree.BasisCase.missed
#print axioms ClockTree.BasisCase.not_apex
#print axioms ClockTree.BasisCase.misses
#print axioms ClockTree.BasisCase.present
#print axioms ClockTree.BasisCase.keep_mark
#print axioms ClockTree.BasisCase.keep_edge
#print axioms ClockTree.BasisCase.forced_step
#print axioms ClockTree.BasisCase.shift_sim
#print axioms ClockTree.BasisCase.head_step
#print axioms ClockTree.BasisCase.seed_length
#print axioms ClockTree.BasisCase.seed_exp
#print axioms ClockTree.BasisCase.pos_line
#print axioms ClockTree.BasisCase.establishes
#print axioms ClockTree.BasisCase.member_rejects
#print axioms ClockTree.BasisCase.body_on_line
#print axioms ClockTree.BasisCase.member_fits
#print axioms ClockTree.BasisCase.pin
#print axioms ClockTree.BasisCase.local_cover
#print axioms ClockTree.BasisCase.uniform_cover
#print axioms ClockTree.BasisCase.card_names
#print axioms ClockTree.BasisCase.card_palette
#print axioms ClockTree.BasisCase.unpad
#print axioms ClockTree.BasisCase.body_eq
#print axioms ClockTree.BasisCase.representative
#print axioms ClockTree.BasisCase.addr_finite
#print axioms ClockTree.BasisCase.demo_finite
#print axioms ClockTree.BasisCase.tagstep
#print axioms ClockTree.BasisCase.body_demo
#print axioms ClockTree.BasisCase.member_demo
#print axioms ClockTree.BasisCase.diagonal
#print axioms ClockTree.BasisCase.weaken
#print axioms ClockTree.BasisCase.trans
#print axioms ClockTree.BasisCase.separate
#print axioms ClockTree.BasisCase.all_fit
#print axioms ClockTree.BasisCase.canonical_basis
#print axioms ClockTree.BasisCase.canonical_maximal
#print axioms ClockTree.BasisCase.max_representative
#print axioms ClockTree.BasisCase.basis_choices
#print axioms ClockTree.BasisCase.palette_total
#print axioms ClockTree.BasisCase.basis_lower
#print axioms ClockTree.BasisCase.minimal_card
#print axioms ClockTree.BasisCase.canonical_size
#print axioms ClockTree.BasisCase.canonical_minimal
#print axioms ClockTree.BasisCase.triple
#print axioms ClockTree.BasisCase.graph_step
#print axioms ClockTree.BasisCase.trace_pin
#print axioms ClockTree.BasisCase.to_timer
#print axioms ClockTree.BasisCase.graph_hit
#print axioms ClockTree.BasisCase.graph_cover
#print axioms ClockTree.BasisCase.sample_exact
#print axioms ClockTree.BasisCase.graph_lower
#print axioms ClockTree.BasisCase.fork_realizes
#print axioms ClockTree.BasisCase.leaf_realizes
#print axioms ClockTree.BasisCase.tree_realizes
#print axioms ClockTree.BasisCase.full_realizes
#print axioms ClockTree.BasisCase.treeQuery_maps
#print axioms ClockTree.BasisCase.treeQuery_fits
#print axioms ClockTree.BasisCase.included_trans
#print axioms ClockTree.BasisCase.graph_dominates
#print axioms ClockTree.BasisCase.graph_upper
#print axioms ClockTree.BasisCase.graph_bound
#print axioms ClockTree.BasisCase.graph_tight
#print axioms ClockTree.BasisCase.graph_capacity
#print axioms ClockTree.BasisCase.boolean_exact
#print axioms ClockTree.BasisCase.unary_exact
#print axioms ClockTree.BasisCase.ushape
#print axioms ClockTree.BasisCase.ubij
#print axioms ClockTree.BasisCase.unary_count
#print axioms ClockTree.BasisCase.recover
#print axioms ClockTree.BasisCase.row_present
#print axioms ClockTree.BasisCase.entry_bij
#print axioms ClockTree.BasisCase.can_return
#print axioms ClockTree.BasisCase.can_carry
#print axioms ClockTree.BasisCase.disabled
#print axioms ClockTree.BasisCase.missing_bij
#print axioms ClockTree.BasisCase.binary_count
#print axioms ClockTree.BasisCase.neg_unary_count
#print axioms ClockTree.BasisCase.neg_binary_count
#print axioms ClockTree.BasisCase.fact_count
#print axioms ClockTree.BasisCase.count_with_root
#print axioms ClockTree.BasisCase.conclusion
