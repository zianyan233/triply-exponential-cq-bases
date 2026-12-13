import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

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

/-! ### Depth -/

namespace ClockTree.Frontier

def depth : Term → ℕ
  | .unit | .mark _ => 0
  | .both s t => max (depth s) (depth t)
  | .out _ t | .inn _ t => depth t + 1

def cut (n : ℕ) : Term → Term
  | .unit => .unit
  | .mark a => .mark a
  | .both s t => .both (cut n s) (cut n t)
  | .out d t => match n with
        | 0 => .unit
        | k+1 => .out d (cut k t)
  | .inn d t => match n with
        | 0 => .unit
        | k+1 => .inn d (cut k t)

variable {P D : Frame} {x : P.V}

theorem depth_cut (n : ℕ) (t : Term) : depth (cut n t) ≤ n := by
  induction t generalizing n with
  | unit | mark _ => simp [cut,depth]
  | both s t hs ht => exact max_le (hs n) (ht n)
  | out _ t h | inn _ t h =>
    cases n with
    | zero => exact le_rfl
    | succ n => exact Nat.succ_le_succ (h _)

theorem holds_cut (n : ℕ) {t : Term} (h : Holds P t x) : Holds P (cut n t) x := by
  induction t generalizing n x with
  | unit | mark _ => exact h
  | both _ _ ih jh => exact ⟨ih _ h.1,jh _ h.2⟩
  | out _ t ih | inn _ t ih =>
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨y,e,k⟩ := h
      exact ⟨y,e,ih n k⟩

theorem cut_again (n : ℕ) (t : Term) : cut n (cut (n+1) t) = cut n t := by
  induction t generalizing n with
  | unit | mark _ => rfl
  | both _ _ ih jh => rw [cut,cut,cut,ih,jh]
  | out _ t ih | inn _ t ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [cut,ih]

def layer (P : Frame) (n : ℕ) : Frame where
  V := Fin (n+2) × P.V
  label v a := v.1.val = 0 ∨ P.label v.2 a
  edge u d v := (u.1.val≤v.1.val+1 ∧ v.1.val≤u.1.val+1) ∧
                (u.1.val=0 ∨ v.1.val=0 ∨ P.edge u.2 d v.2)

theorem wildcard (n : ℕ) (t : Term) (x : P.V) :
    Holds (layer P n) t ((0 : Fin (n+2)),x) := by
  induction t with
  | unit => trivial
  | mark a => exact Or.inl rfl
  | both _ _ h k => exact ⟨h,k⟩
  | out _ _ h | inn _ _ h => exact ⟨(0,x),⟨⟨by simp,by simp⟩,Or.inl rfl⟩,h⟩

theorem lift_cut {n : ℕ} (k : ℕ) (lt : k+1 < n+2) (t : Term) (x : P.V)
    (h : Holds P (cut k t) x) : Holds (layer P n) t ((⟨_,lt⟩ : Fin (n+2)),x) := by
  induction t generalizing k x with
  | unit => trivial
  | mark a => exact Or.inr h
  | both _ _ ih jh => exact ⟨ih k lt x h.1,jh k lt x h.2⟩
  | out d t ih =>
    cases k with
    | zero => exact ⟨(0,x),⟨⟨by simp,by simp⟩,Or.inr (Or.inl rfl)⟩,wildcard n t x⟩
    | succ k =>
      obtain ⟨y,e,t0⟩ := h
      have a : k+1<n+2 := by omega
      exact ⟨(⟨_,a⟩,y),⟨⟨le_rfl,by simp⟩,Or.inr (Or.inr e)⟩,ih _ _ y t0⟩
  | inn d t ih =>
    cases k with
    | zero => exact ⟨(0,x),⟨⟨by simp,by simp⟩,Or.inl rfl⟩,wildcard n t x⟩
    | succ k =>
      obtain ⟨y,e,t0⟩ := h
      have a : k+1<n+2 := by omega
      exact ⟨(⟨_,a⟩,y),⟨⟨by simp,le_rfl⟩,Or.inr (Or.inr e)⟩,ih _ _ y t0⟩

theorem lower_cut {n : ℕ} (t : Term) (v : Fin (n+2) × P.V)
    (k : depth t < v.1.val) (h : Holds (layer P n) t v) : Holds P t v.2 := by
  induction t generalizing v with
  | unit => trivial
  | mark a => exact Or.resolve_left h (by omega)
  | both s t ih jh =>
    simp only [depth,max_lt_iff] at k
    exact ⟨ih _ k.1 h.1,jh _ k.2 h.2⟩
  | out d t ih =>
    obtain ⟨⟨i,y⟩,⟨⟨l,_⟩,e⟩,g⟩ := h
    change v.1.val ≤ i.val+1 at l
    change depth t + 1 < v.1.val at k
    have r : v.1.val=0 ∨ i.val=0 ∨ P.edge v.2 d y := e
    exact ⟨y,(r.resolve_left (by omega)).resolve_left (by omega),ih (i,y) (by simpa using
      (show depth t < i.val by omega)) g⟩
  | inn d t ih =>
    obtain ⟨⟨i,y⟩,⟨⟨_,l⟩,e⟩,g⟩ := h
    change v.1.val ≤ i.val+1 at l
    change depth t + 1 < v.1.val at k
    have r : i.val=0 ∨ v.1.val=0 ∨ P.edge y d v.2 := e
    exact ⟨y,(r.resolve_left (by omega)).resolve_left (by omega),ih (i,y) (by simpa using
      (show depth t < i.val by omega)) g⟩

def entails (s t : Term) := ∀ (A : Frame), Finite A.V → ∀ x, Holds A s x → Holds A t x

theorem truncate [Finite P.V] {s t : Term} {n : ℕ} (e : entails s t)
    (d : depth t ≤ n) (h : Holds P (cut n s) x) : Holds P t x := by
  let _ := Fintype.ofFinite P.V
  have f : Finite (layer P n).V := inferInstanceAs (Finite (Fin (n+2) × P.V))
  have g := e (layer P n) f _ (lift_cut n (Nat.lt_succ_self (n+1)) s x h)
  exact lower_cut t _ (Nat.lt_succ_of_le d) g

end ClockTree.Frontier

/-! ### Profile -/

namespace ClockTree.Frontier

variable {P D : Frame}

/-- Collapse a finite disjunction of possible images by conjoining
counterexamples with the same root. -/
theorem compact (D : Frame) [Fintype D.V]
    (U : Term → Prop) (one : U .unit) (both : ∀ s t, U s → U t → U (.both s t)) :
    ∃ u, U u ∧ ∀ b, Holds D u b → ∀ s, U s → Holds D s b := by
  classical
  suffices h : ∀ f : Finset D.V, ∃ u, U u ∧ ∀ b ∈ f, Holds D u b → ∀ s, U s → Holds D s b by
    obtain ⟨u,h,k⟩ := h Finset.univ
    exact ⟨u,h,fun b => k b (Finset.mem_univ _)⟩
  intro f
  induction f using Finset.induction_on with
  | empty => exact ⟨_,one,fun b h => (Finset.notMem_empty b h).elim⟩
  | @insert b f _ ih =>
    obtain ⟨u,a,g⟩ := ih
    by_cases all : ∀ s, U s → Holds D s b
    · refine ⟨u,a,?_⟩
      intro c hc hu
      rcases Finset.mem_insert.mp hc with rfl|h
      · exact all
      · exact g c h hu
    · obtain ⟨v,hv,bad⟩ := not_forall.mp all |>.imp fun _ => Classical.not_imp.mp
      refine ⟨_,both u v a hv,?_⟩
      intro c hc hu
      rcases Finset.mem_insert.mp hc with rfl|h
      · exact (bad hu.2).elim
      · exact g c h hu.1

abbrev Trio (P D : Frame) := P.V × D.V × D.V

def Family (P D : Frame) (n : ℕ) (p : P.V) (a : D.V) (s : Term) :=
  Holds P s p ∧ Holds D (cut n s) a

def profile (P D : Frame) (n : ℕ) (z : Trio P D) :=
  ∀ s, Family P D n z.1 z.2.1 s → Holds D s z.2.2

def step (P D : Frame) (R : Trio P D → Prop) (z : Trio P D) :=
  (∀ l, P.label z.1 l → D.label z.2.1 l → D.label z.2.2 l) ∧
  (∀ d p a, P.edge z.1 d p → D.edge z.2.1 d a →
      ∃ b, D.edge z.2.2 d b ∧ R (p,a,b)) ∧
  (∀ d p a, P.edge p d z.1 → D.edge a d z.2.1 →
      ∃ b, D.edge b d z.2.2 ∧ R (p,a,b))

theorem assembled (P D : Frame) [Fintype D.V] (n : ℕ) (p : P.V) (a : D.V) :
    ∃ u, Family P D n p a u ∧ ∀ b, Holds D u b → profile P D n (p,a,b) :=
  compact D _ ⟨trivial,trivial⟩
    (fun _ _ h g => ⟨⟨h.1,g.1⟩,⟨h.2,g.2⟩⟩)

theorem recurrence (P D : Frame) [Fintype D.V] (n : ℕ) :
    profile P D (n+1) = step P D (profile P D n) := by
  funext z
  apply propext
  constructor
  · intro h
    refine ⟨fun l p a => h (.mark l) ⟨p,a⟩,?_,?_⟩
    · intro d p a ep ea
      obtain ⟨u,⟨f,g⟩,k⟩ := assembled P D n p a
      obtain ⟨b,e,t⟩ := h (.out d u) ⟨⟨p,ep,f⟩,⟨a,ea,g⟩⟩
      exact ⟨b,e,k b t⟩
    · intro d p a ep ea
      obtain ⟨u,⟨f,g⟩,k⟩ := assembled P D n p a
      obtain ⟨b,e,t⟩ := h (.inn d u) ⟨⟨p,ep,f⟩,⟨a,ea,g⟩⟩
      exact ⟨b,e,k b t⟩
  · rintro ⟨lab,out,inn⟩ s ⟨h,g⟩
    induction s with
    | unit => trivial
    | mark l => exact lab l h g
    | both _ _ ih jh => exact ⟨ih h.1 g.1,jh h.2 g.2⟩
    | out d u =>
      obtain ⟨p,ep,hp⟩ := h
      obtain ⟨a,ea,ha⟩ := g
      obtain ⟨b,e,k⟩ := out d p a ep ea
      exact ⟨b,e,k u ⟨hp,ha⟩⟩
    | inn d u =>
      obtain ⟨p,ep,hp⟩ := h
      obtain ⟨a,ea,ha⟩ := g
      obtain ⟨b,e,k⟩ := inn d p a ep ea
      exact ⟨b,e,k u ⟨hp,ha⟩⟩

theorem more (P D : Frame) (n : ℕ) (z : Trio P D) :
    profile P D n z → profile P D (n+1) z := by
  rintro h s ⟨hp,ha⟩
  have a := holds_cut n ha
  rw [cut_again] at a
  exact h s ⟨hp,a⟩

def full (P D : Frame) (p : P.V) (b : D.V) :=
  ∀ t, Holds P t p → Holds D t b

def atZero (P D : Frame) (z : Trio P D) :=
  (∀ l, P.label z.1 l → D.label z.2.1 l → D.label z.2.2 l) ∧
  (∀ d p, P.edge z.1 d p → ∃ b, D.edge z.2.2 d b ∧ full P D p b) ∧
  (∀ d p, P.edge p d z.1 → ∃ b, D.edge b d z.2.2 ∧ full P D p b)

theorem zero (P D : Frame) [Fintype D.V] : profile P D 0 = atZero P D := by
  funext z
  apply propext
  constructor
  · intro h
    refine ⟨fun l p a => h (.mark l) ⟨p,a⟩,?_,?_⟩
    · intro d p ep
      obtain ⟨u,f,k⟩ := compact D (fun t => Holds P t p) trivial (fun _ _ h g => ⟨h,g⟩)
      obtain ⟨b,e,t⟩ := h (.out d u) ⟨⟨p,ep,f⟩,trivial⟩
      exact ⟨b,e,k b t⟩
    · intro d p ep
      obtain ⟨u,f,k⟩ := compact D (fun t => Holds P t p) trivial (fun _ _ h g => ⟨h,g⟩)
      obtain ⟨b,e,t⟩ := h (.inn d u) ⟨⟨p,ep,f⟩,trivial⟩
      exact ⟨b,e,k b t⟩
  · rintro ⟨lab,out,inn⟩ s ⟨h,g⟩
    induction s with
    | unit => trivial
    | mark l => exact lab l h g
    | both _ _ ih jh => exact ⟨ih h.1 g.1,jh h.2 g.2⟩
    | out d u =>
      obtain ⟨p,ep,hp⟩ := h
      obtain ⟨b,e,k⟩ := out d p ep
      exact ⟨b,e,k u hp⟩
    | inn d u =>
      obtain ⟨p,ep,hp⟩ := h
      obtain ⟨b,e,k⟩ := inn d p ep
      exact ⟨b,e,k u hp⟩

theorem sim_full (P D : Frame) [Fintype D.V] : Sim P D (full P D) := by
  constructor
  · intro x y h a k
    exact h (.mark a) k
  · intro x y h d p hp
    obtain ⟨u,f,k⟩ := compact D (fun t => Holds P t p) trivial (fun _ _ g j => ⟨g,j⟩)
    obtain ⟨b,e,t⟩ := h (.out d u) ⟨p,hp,f⟩
    exact ⟨b,e,k b t⟩
  · intro x y h d p hp
    obtain ⟨u,f,k⟩ := compact D (fun t => Holds P t p) trivial (fun _ _ g j => ⟨g,j⟩)
    obtain ⟨b,e,t⟩ := h (.inn d u) ⟨p,hp,f⟩
    exact ⟨b,e,k b t⟩

end ClockTree.Frontier

/-! ### Bound -/

namespace ClockTree.Frontier

variable (P D : Frame) [Fintype P.V] [Fintype D.V]

noncomputable def seen (n : ℕ) : Finset (Trio P D) := by
  classical
  exact Finset.univ.filter (profile P D n)

theorem seen_iff (n : ℕ) (z : Trio P D) : z ∈ seen P D n ↔ profile P D n z := by
  classical
  simp [seen]

theorem asc (n : ℕ) : seen P D n ⊆ seen P D (n+1) := by
  intro z h
  rw [seen_iff] at h ⊢
  exact more P D n z h

theorem stable (n : ℕ) (h : seen P D n = seen P D (n+1)) :
    seen P D (n+1) = seen P D (n+1+1) := by
  have e : profile P D n = profile P D (n+1) := by
    funext z; apply propext; rw [←seen_iff,←seen_iff,h]
  apply Finset.ext
  intro z
  rw [seen_iff,seen_iff,recurrence P D (n+1),←e,← recurrence,e]

theorem grow (n : ℕ) :
    seen P D n = seen P D (n+1) ∨ n+1 ≤ (seen P D (n+1)).card := by
  by_cases h : seen P D n = seen P D (n+1)
  · exact Or.inl h
  · have k : (seen P D n).card < (seen P D (n+1)).card := by
      by_contra hn
      exact h (Finset.eq_of_subset_of_card_le (asc P D n) (not_lt.mp hn))
    right
    induction n with
    | zero => omega
    | succ n ih =>
      have hn : seen P D n ≠ seen P D (n+1) := fun e => h (stable P D n e)
      have lt : (seen P D n).card < (seen P D (n+1)).card := by
        by_contra bad
        exact hn (Finset.eq_of_subset_of_card_le (asc P D n) (not_lt.mp bad))
      have z := ih hn lt
      omega

def limit := Fintype.card (Trio P D)

theorem size : limit P D = Fintype.card P.V * Fintype.card D.V ^ 2 := by
  simp [limit,Trio,pow_two]

theorem fixed : seen P D (limit P D) = seen P D (limit P D + 1) :=
  (grow P D _).resolve_right (fun h => Nat.not_succ_le_self _ (h.trans (Finset.card_le_univ _)))

theorem saturate (n : ℕ) : seen P D n ⊆ seen P D (limit P D) := by
  by_cases c : n ≤ limit P D
  · suffices ∀ i, n ≤ i → seen P D n ⊆ seen P D i from this _ c
    intro i h
    induction i,h using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ i _ ih => exact Finset.Subset.trans ih (asc _ _ _)
  · have c' : limit P D ≤ n := (not_le.mp c).le
    suffices ∀ i, limit P D ≤ i → seen P D i = seen P D (limit P D) ∧
        seen P D i = seen P D (i+1) from (this n c').1.subset
    intro i h
    induction i,h using Nat.le_induction with
    | base => exact ⟨rfl,fixed P D⟩
    | succ i _ ih => exact ⟨ih.2.symm.trans ih.1,stable P D _ ih.2⟩

variable {P D}

def fits (p : P.V) (R : D.V → Prop) (t : Term) :=
  Holds P t p ∧ ¬∃ a, R a ∧ Holds D t a

def basis (p : P.V) (R : D.V → Prop) (B : Finset Term) :=
  (∀ b ∈ B, fits (P:=P) (D:=D) p R b) ∧
  ∀ t, fits (P:=P) (D:=D) p R t → ∃ b ∈ B, entails t b

def test (p : P.V) (R : D.V → Prop) (n : ℕ) :=
  ∀ a, R a → ∃ b, R b ∧ profile P D n (p,a,b)

omit [Fintype P.V] [Fintype D.V] in
theorem safe (p : P.V) (R : D.V → Prop) (n : ℕ) (h : test (P:=P) (D:=D) p R n)
    {t : Term} (f : fits (P:=P) (D:=D) p R t) : fits (P:=P) (D:=D) p R (cut n t) := by
  refine ⟨holds_cut n f.1,?_⟩
  rintro ⟨a,ha,g⟩
  obtain ⟨b,hb,hp⟩ := h a ha
  exact f.2 ⟨b,hb,hp t ⟨f.1,g⟩⟩

omit [Fintype P.V] in
theorem necessary (p : P.V) (R : D.V → Prop) (n : ℕ)
    (h : ∀ t, fits (P:=P) (D:=D) p R t → fits (P:=P) (D:=D) p R (cut n t)) :
    test (P:=P) (D:=D) p R n := by
  intro a ha
  obtain ⟨u,⟨pos,neg⟩,un⟩ := assembled P D n p a
  have yes : ∃ b, R b ∧ Holds D u b := by
    by_contra no
    exact (h u ⟨pos,no⟩).2 ⟨a,ha,neg⟩
  obtain ⟨b,hb,k⟩ := yes
  exact ⟨b,hb,un b k⟩

theorem finite_forces_test (p : P.V) (R : D.V → Prop) (B : Finset Term)
    (h : basis (P:=P) (D:=D) p R B) : test (P:=P) (D:=D) p R (limit P D) := by
  let n := B.sup depth
  have k : test (P:=P) (D:=D) p R n := by
    apply necessary
    intro t ht
    obtain ⟨b,hb,e⟩ := h.2 t ht
    refine ⟨holds_cut n ht.1,?_⟩
    rintro ⟨a,ra,f⟩
    have g : depth b ≤ n := Finset.le_sup hb
    exact (h.1 b hb).2 ⟨a,ra,truncate e g f⟩
  intro a ha
  obtain ⟨b,hb,g⟩ := k a ha
  exact ⟨b,hb,(seen_iff _ _ _ _).mp (saturate P D n ((seen_iff _ _ _ _).mpr g))⟩

end ClockTree.Frontier

/-! ### Shrink -/

namespace ClockTree.Frontier
open Classical
noncomputable section

def atom : Bool × Bool → Atom
  | (false,false) => .first
  | (false,true) => .last
  | (true,b) => .tag b

def glyph (S : Finset Term) : (Option (Bool × Bool)) ⊕ ((Bool × Bool) × ↥S) → Term
  | .inl none => .unit
  | .inl (some a) => .mark (atom a)
  | .inr ((false,d),s) => .out d s.1
  | .inr ((true,d),s) => .inn d s.1

def choices (S : Finset Term) := Finset.univ.image (glyph S)

theorem choices_size (S : Finset Term) : (choices S).card ≤ 5 + 4*S.card := by
  apply le_trans (Finset.card_image_le (s:=Finset.univ) (f:=glyph S))
  simp [Fintype.card_sum,Fintype.card_prod]

theorem unit_choice (S : Finset Term) : Term.unit ∈ choices S :=
  Finset.mem_image.mpr ⟨.inl none,Finset.mem_univ _,rfl⟩

theorem mark_choice (S : Finset Term) (a : Atom) : Term.mark a ∈ choices S := by
  obtain ⟨d,rfl⟩ : ∃ d, atom d=a := by
    cases a with
    | first => exact ⟨(false,false),rfl⟩
    | last => exact ⟨(false,true),rfl⟩
    | tag b => exact ⟨(true,b),rfl⟩
  exact Finset.mem_image.mpr ⟨.inl (some d),Finset.mem_univ _,rfl⟩

theorem out_choice {S : Finset Term} (d : Bool) {u : Term} (h : u ∈ S) :
    Term.out d u ∈ choices S :=
  Finset.mem_image.mpr ⟨.inr ((false,d),⟨u,h⟩),Finset.mem_univ _,rfl⟩

theorem inn_choice {S : Finset Term} (d : Bool) {u : Term} (h : u ∈ S) :
    Term.inn d u ∈ choices S :=
  Finset.mem_image.mpr ⟨.inr ((true,d),⟨u,h⟩),Finset.mem_univ _,rfl⟩

def meet {J : Type} (f : J → Term) : List J → Term
  | [] => .unit
  | a :: as => .both (f a) (meet f as)

theorem meet_iff {J : Type} (f : J → Term) (as : List J) (D : Frame) (x : D.V) :
    Holds D (meet f as) x ↔ ∀ a ∈ as, Holds D (f a) x := by
  induction as with
  | nil => simp [meet,Holds]
  | cons a as ih => simp only [meet,Holds,ih,List.forall_mem_cons]

variable (D : Frame) [Fintype D.V]

def merge (S : Finset Term) (f : D.V → ↥(choices S)) :=
  meet (fun a => (f a).val) (Finset.univ : Finset D.V).toList

def shell (S : Finset Term) := Finset.univ.image (merge D S)

theorem merge_iff (S : Finset Term) (f : D.V → ↥(choices S)) (P : Frame) (x : P.V) :
    Holds P (merge D S f) x ↔ ∀ a, Holds P (f a).val x := by
  rw [merge,meet_iff]
  simp

theorem shell_size (S : Finset Term) :
    (shell D S).card ≤ (5+4*S.card) ^ Fintype.card D.V := by
  apply le_trans (Finset.card_image_le (s:=Finset.univ) (f:=merge D S))
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_coe]
  exact Nat.pow_le_pow_left (choices_size S) _

def summary (t v : Term) := entails t v ∧ ∀ x, Holds D v x → Holds D t x

omit [Fintype D.V] in
theorem choose_failed (n : ℕ) (S : Finset Term)
    (sub : ∀ u, depth u+1 ≤ n → ∃ v ∈ S, summary D u v)
    (t : Term) (h : depth t ≤ n) (a : D.V) (no : ¬Holds D t a) :
    ∃ u ∈ choices S, entails t u ∧ ¬Holds D u a := by
  induction t with
  | unit => exact (no trivial).elim
  | mark b => exact ⟨_,mark_choice _ b,fun _ _ _ l => l,no⟩
  | both s t ih jh =>
    have c := max_le_iff.mp h
    by_cases f : Holds D s a
    · obtain ⟨u,m,k,bad⟩ := jh c.2 (fun g => no ⟨f,g⟩)
      exact ⟨_,m,fun P F x u0 => k P F x u0.2,bad⟩
    · obtain ⟨u,m,k,bad⟩ := ih c.1 f
      exact ⟨_,m,fun P F x u0 => k P F x u0.1,bad⟩
  | out d t _ =>
    obtain ⟨u,m,up,down⟩ := sub t h
    refine ⟨_,out_choice d m,?_,?_⟩
    · rintro P F x ⟨y,e,q⟩
      exact ⟨y,e,up P F y q⟩
    · rintro ⟨y,e,q⟩
      exact no ⟨y,e,down y q⟩
  | inn d t _ =>
    obtain ⟨u,m,up,down⟩ := sub t h
    refine ⟨_,inn_choice d m,?_,?_⟩
    · rintro P F x ⟨y,e,q⟩
      exact ⟨y,e,up P F y q⟩
    · rintro ⟨y,e,q⟩
      exact no ⟨y,e,down y q⟩

theorem summarize (n : ℕ) (S : Finset Term)
    (sub : ∀ u, depth u+1 ≤ n → ∃ v ∈ S, summary D u v)
    (t : Term) (h : depth t ≤ n) : ∃ v ∈ shell D S, summary D t v := by
  have aux (a : D.V) :
      ∃ v : ↥(choices S), entails t v.1 ∧ (Holds D v.1 a → Holds D t a) := by
    by_cases e : Holds D t a
    · exact ⟨⟨_,unit_choice S⟩,fun _ _ _ _ => trivial,fun _ => e⟩
    · obtain ⟨u,m,g,k⟩ := choose_failed D n S sub t h a e
      exact ⟨⟨u,m⟩,g,fun l => (k l).elim⟩
  choose f up down using aux
  refine ⟨_,Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,?_,?_⟩
  · intro P F x h0
    exact (merge_iff D _ _ P x).mpr (fun a => up a P F x h0)
  · intro a h0
    exact down a ((merge_iff D _ _ D a).mp h0 a)

def catalogue : ℕ → Finset Term
  | 0 => shell D ∅
  | n+1 => shell D (catalogue n)

def price (m : ℕ) : ℕ → ℕ
  | 0 => 5^m
  | n+1 => (5+4*price m n)^m

theorem catalogue_size (n : ℕ) : (catalogue D n).card ≤ price (Fintype.card D.V) n := by
  induction n with
  | zero => simpa [price,catalogue] using shell_size D ∅
  | succ n ih =>
    rw [catalogue,price]
    exact (shell_size D _).trans (Nat.pow_le_pow_left (by omega) _)

theorem reduce (n : ℕ) (t : Term) (h : depth t ≤ n) :
    ∃ v ∈ catalogue D n, summary D t v := by
  induction n generalizing t with
  | zero => exact summarize D 0 ∅ (by intro u e; omega) _ h
  | succ n ih =>
    exact summarize D (n+1) (catalogue D n)
      (fun u e => ih u (Nat.le_of_succ_le_succ e)) _ h

end
end ClockTree.Frontier

/-! ### Criterion -/

namespace ClockTree.Frontier

variable {P D : Frame} [Fintype P.V] [Fintype D.V]

theorem build (p : P.V) (R : D.V → Prop) (n : ℕ) (h : test (P:=P) (D:=D) p R n) :
    ∃ B, basis (P:=P) (D:=D) p R B ∧ B.card ≤ price (Fintype.card D.V) n := by
  classical
  refine ⟨(catalogue D n).filter (fits (P:=P) (D:=D) p R),⟨?_,?_⟩,
    (Finset.card_filter_le ..).trans (catalogue_size D n)⟩
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · intro t f
    obtain ⟨v,m,u,d⟩ := reduce D n (cut n t) (depth_cut n t)
    have g := safe p R n h f
    have fv : fits (P:=P) (D:=D) p R v := by
      refine ⟨u P inferInstance p g.1,?_⟩
      rintro ⟨a,ra,ha⟩
      exact g.2 ⟨a,ra,d a ha⟩
    exact ⟨v,Finset.mem_filter.mpr ⟨m,fv⟩,fun A F x e => u A F x (holds_cut n e)⟩

theorem criterion (p : P.V) (R : D.V → Prop) :
    (∃ B, basis (P:=P) (D:=D) p R B) ↔ test (P:=P) (D:=D) p R (limit P D) := by
  constructor
  · rintro ⟨B,h⟩
    exact finite_forces_test p R B h
  · intro h
    obtain ⟨B,g,_⟩ := build p R _ h
    exact ⟨B,g⟩

theorem sharp_depth (p : P.V) (R : D.V → Prop)
    (h : ∃ B, basis (P:=P) (D:=D) p R B) :
    ∃ B, basis (P:=P) (D:=D) p R B ∧
      B.card ≤ price (Fintype.card D.V) (Fintype.card P.V * Fintype.card D.V ^ 2) := by
  rw [←size]
  exact build p R _ ((criterion p R).mp h)

end ClockTree.Frontier

/-! ### Packing -/

namespace Addressed.Packing

def width (m : ℕ) := Nat.clog 2 m
theorem expand (r u v : ℕ) (hr : 0 < r) (hu : r ≤ 2^u) :
    width v ≤ u + v/r := by
  apply (Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr
  rw [pow_add]
  have t : v ≤ r*(v/r+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.div_add_mod v r
    have k := Nat.mod_lt v hr
    omega
  exact t.trans (Nat.mul_le_mul hu Nat.lt_two_pow_self)

theorem cost (r u m c : ℕ) (hr : 0 < r) (hu : r ≤ 2^u) (mc : m≤c) :
    r * width m ≤ (if c < r then r*u else 0) + (u+1)*c := by
  have wc : width m ≤ width c := Nat.clog_mono_right _ mc
  split
  · rename_i a
    have g := (Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr (a.le.trans hu)
    exact le_trans (Nat.mul_le_mul_left r (wc.trans g)) (Nat.le_add_right _ _)
  · rename_i a
    rw [Nat.zero_add,Nat.add_mul,Nat.one_mul,Nat.mul_comm u c]
    refine le_trans (Nat.mul_le_mul_left r (wc.trans (expand _ _ _ hr hu))) ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (not_lt.mp a)) (Nat.mul_div_le c r)

theorem padded {u v : List Bool} (D : ℕ) (h : u.length ≤ D) (k : v.length ≤ D)
    (e : (fun i : Fin D => u[i.val]?) = (fun i : Fin D => v[i.val]?)) :
    u=v := by
  apply List.ext_getElem?
  intro i
  by_cases a : i<D
  · exact congrFun e ⟨i,a⟩
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

variable {I : Type} [Fintype I]
open Finset

theorem packing (files : I → List Bool) (distinct : Function.Injective files)
    (m c : I → ℕ) (mc : ∀ i, m i ≤ c i) (r u D : ℕ)
    (hr : 0<r) (hu : r ≤ 2^u) (short : ∀ i, c i<r → (files i).length ≤ D) :
    r * (∑ i, width (m i)) ≤ 3^D*(r*u) + (u+1)*(∑ i, c i) := by
  classical
  let S := Finset.univ.filter fun i => c i<r
  let f : S → (Fin D → Option Bool) := fun i j => (files i.1)[j.val]?
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    apply distinct
    exact padded D (short _ (Finset.mem_filter.mp i.2).2) (short _ (Finset.mem_filter.mp j.2).2) e
  have card : S.card ≤ 3^D := by
    simpa using Fintype.card_le_of_injective f inj
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s:=univ) (fun i _ => cost r u (m i) (c i) hr hu (mc i))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ card) _

theorem radius (m : I → ℕ) :
    (∏ i, m i) ≤ 2 ^ (∑ i, width (m i)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_pow_clog (b:=2) (by decide) _)

end Addressed.Packing

/-! ### Budget -/

namespace ClockTree.Frontier
open Addressed.Packing

theorem price_power (m k : ℕ) : price m k ≤ 2^((5*(m+1))^(k+1)) := by
  induction k with
  | zero =>
    rw [price,pow_one]
    have h : 5^m ≤ (2^3)^m := Nat.pow_le_pow_left (by decide) _
    rw [←pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  | succ k ih =>
    rw [price,pow_succ (5*(m+1)) (k+1)]
    let l := (5*(m+1))^(k+1)
    have hl : 0<l := Nat.pow_pos (by omega)
    have hm : 0<2^l := Nat.pow_pos (by decide)
    have h : 5+4*price m k ≤ 2^(4+l) := by
      rw [pow_add]
      change price m k ≤ 2^l at ih
      change _ ≤ 16*2^l
      omega
    apply le_trans (Nat.pow_le_pow_left h m)
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have t : 4+l ≤ 5*l := by omega
    exact (Nat.mul_le_mul t (Nat.le_succ m)).trans_eq (by rw [Nat.mul_comm 5,Nat.mul_assoc])

theorem tower (m k : ℕ) : price m k ≤ 2^(2^(width (5*(m+1))*(k+1))) := by
  apply (price_power _ _).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

variable {I : Type} [Fintype I] (files : I → List Bool) (distinct : Function.Injective files)
    (v c : I → ℕ)

include distinct in
theorem facts (act : ∀ i, v i ≤ 2*c i)
    (short : ∀ i, (files i).length ≤ 4*c i+2+(2*c i+1)*width (2*c i+1))
    (r u : ℕ) (hr : 0<r) (hu : r≤2^u) :
    r * (∑ i, width (v i)) ≤ 3^(2*r+2+r*u)*(r*u) + (u+1)*(2*∑ i,c i) := by
  rw [Finset.mul_sum (a:=2)]
  apply packing files distinct v (fun i => 2*c i) act r u _ hr hu
  intro i h
  apply (short i).trans
  have a : 2*c i + 1 ≤ r := h
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul a
    ((Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr (a.trans hu)))

include distinct in
theorem bits (act : ∀ i, v i ≤ (files i).length)
    (r u : ℕ) (hr : 0<r) (hu : r≤2^u) :
    r * (∑ i, width (v i)) ≤ 3^r*(r*u) + (u+1)*(∑ i,(files i).length) :=
  packing files distinct v (fun i => (files i).length) act r u r hr hu (fun _ h => h.le)

variable {P D : Frame} [Fintype P.V] [Fintype D.V]

theorem diameter (p : P.V) (R : D.V → Prop) (dom : Fintype.card P.V ≤ ∏ i,v i)
    (h : ∃ B, basis (P:=P) (D:=D) p R B) :
    ∃ B, basis (P:=P) (D:=D) p R B ∧
      B.card ≤ 2^(2^(width (5*(Fintype.card D.V+1))*
        (2^(∑ i, width (v i))*Fintype.card D.V^2+1))) := by
  obtain ⟨B,ok,sz⟩ := sharp_depth p R h
  refine ⟨B,ok,(sz.trans (tower _ _)).trans ?_⟩
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ (dom.trans (radius v))))

end ClockTree.Frontier

/-! ### Core -/

namespace ClockTree.BasisCase

abbrev Word := List Bool

structure Single where
  I : Type
  first : I
  Q : I → Type
  start : (i : I) → Q i
  delta : (i : I) → Q i → Bool → Q i
  win : (i : I) → Q i → Prop
  word : Word
  sole : ∀ s : Word, (∀ i, win i (s.foldl (delta i) (start i))) ↔ s=word

def seed (k : Single) := k.word
def amount (k : Single) := 2^(2^k.word.length)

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

def candidate (k : Single) (g : Palette (seed k).length) := member (seed k) (padded g)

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


theorem palette_total (k : Single) : Fintype.card (Palette (seed k).length) = amount k :=
  card_palette _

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

theorem tagstep {x : (demo n f).V} (e : (demo n f).edge (some (a,u)) d x)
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

theorem diagonal (k : Single) (a b : Palette (seed k).length) :
    Holds (demo (seed k).length (padded a)) (candidate k b) none ↔ b = a := by
  unfold candidate
  rw [member_demo]
  constructor
  · intro h
    funext p
    exact (unpad b p).symm.trans ((h p.val p.property).trans (unpad a p))
  · rintro rfl v _
    rfl

structure Marked where
  db : Frame
  mark : db.V → Prop

def Maps (X Y : Marked) :=
  ∃ f : Hom X.db Y.db, ∀ x, X.mark x → Y.mark (f.f x)

def sat (t : Term) (Y : Marked) :=
  ∃ y, Y.mark y ∧ Holds Y.db t y

def pointed (D : Frame) (x : D.V) : Marked := ⟨D,fun y => y=x⟩

def negativeAt := pointed N Kind.apex

variable {X Y : Marked}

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

end ClockTree.BasisCase

/-! ### Sing -/

namespace ClockTree.BasisCase

variable {k : Single} {D : Frame} {X : Marked} {x y : D.V} {d : Bool}

def comp (k : Single) (i : k.I) : Frame where
  V := Option (k.Q i)
  label v a := match a with
    | .tag _ => True
    | _ => ∃ z, v = some z ∧ k.win i z
  edge v b w := match v with
    | none => b=false ∧ w=some (k.start i)
    | some z => w=some (k.delta i z b)

def positiveAt (k : Single) (i : k.I) := pointed (comp k i) none

def GraphFit (k : Single) (X : Marked) :=
  (∀ i, Maps X (positiveAt k i)) ∧ ¬Maps X negativeAt

def good (k : Single) (z : ∀ i, k.Q i) (s : Word) :=
  ∀ i, k.win i (s.foldl (k.delta i) (z i))

def advance (k : Single) (z : ∀ i, k.Q i) (b : Bool) := fun i => k.delta i (z i) b

def aligned (u : ∀ i, Hom D (comp k i)) (x : D.V) (z : ∀ i, k.Q i) :=
  ∀ i, (u i).f x = some (z i)

theorem progressed (u : ∀ i, Hom D (comp k i)) (z : ∀ i, k.Q i) (h : aligned u x z)
    (e : D.edge x d y) : aligned u y (advance k z d) := by
  intro i
  have a := (u i).edge e
  rw [h i] at a
  exact a

theorem at_end (u : ∀ i, Hom D (comp k i)) (z : ∀ i, k.Q i) (h : aligned u x z)
    {b : Bool} (e : D.label x (terminal b)) : good k z [] := by
  intro i
  have a := (u i).mark e
  rw [h i] at a
  have t : ∃ q, some (z i) = some q ∧ k.win i q := by cases b <;> exact a
  obtain ⟨q,r,tq⟩ := t
  exact (Option.some.inj r).symm ▸ tq

theorem trace_pin (u : ∀ i, Hom D (comp k i)) (z : ∀ i, k.Q i)
    (g : G D x) (h : aligned u x z)
    (uniq : ∀ v w, good k z v → good k z w → v=w) :
    ∃ s, good k z s ∧ ∃ f, Holds D (body s f) x := by
  induction g generalizing z with
  | @halt x b hb => exact ⟨[],at_end u z h hb,fun _ => b,hb⟩
  | @join x y w d e ey ay _ ew aw _ iy iw =>
    have unique_next (b : Bool) (v t : Word)
        (hv : good k (advance k z b) v) (ht : good k (advance k z b) t) : v = t :=
      (List.cons.inj (uniq (b::v) (b::t) hv ht)).2
    obtain ⟨s,hs,f,hf⟩ := iy _ (progressed u z h ey) (unique_next d)
    obtain ⟨t,ht,j,hj⟩ := iw _ (progressed u z h ew) (unique_next e)
    obtain ⟨rfl,rfl⟩ := List.cons.inj (uniq (d::s) (e::t) hs ht)
    exact ⟨d::s,hs,glue f j,⟨_,ey,ay,hf⟩,⟨_,ew,aw,hj⟩⟩

theorem graph_hit (h : GraphFit k X) : ∃ a, sat (candidate k a) X := by
  choose u hu using h.1
  have mark (i : k.I) (x : X.db.V) (m : X.mark x) : (u i).f x = none := hu i x m
  have first : ∀ {x y b}, X.db.edge x b y → ¬X.mark y := by
    intro x y b e m
    have a : (comp k k.first).edge ((u k.first).f x) b ((u k.first).f y) :=
      (u k.first).edge e
    rw [mark k.first y m] at a
    cases r : (u k.first).f x <;> simp [r,comp] at a
  obtain ⟨x,hx,y,d,e,g⟩ := graph_step h.2 first
  have he (i : k.I) : d = false ∧ (u i).f y = some (k.start i) := by
    have a : (comp k i).edge ((u i).f x) d ((u i).f y) := (u i).edge e
    rw [mark i x hx] at a
    exact a
  have ue (v t : Word) (hv : good k k.start v) (ht : good k k.start t) : v=t :=
    ((k.sole _).mp hv).trans ((k.sole _).mp ht).symm
  obtain ⟨s,hs,f,hf⟩ := trace_pin (k:=k) (D:=X.db) u k.start g (fun i => (he i).2) ue
  have eq : s = seed k := (k.sole _).mp hs
  have dd := (he k.first).1
  subst d s
  let a := extractPat (seed k).length f
  have hp : body (seed k) (padded a) = body (seed k) f := by
    apply body_eq
    intro p lp
    exact unpad a ⟨p,lp⟩
  refine ⟨a,x,hx,y,e,?_⟩
  rw [hp]
  exact hf

theorem body_fit (k : Single) (i : k.I) (z : k.Q i) (s : Word) (f : Pattern)
    (h : k.win i (s.foldl (k.delta i) z)) : Holds (comp k i) (body s f) (some z) := by
  induction s generalizing z f with
  | nil =>
    have a : ∃ t, some z = some t ∧ k.win i t := ⟨z,rfl,h⟩
    simp only [body,terminal]
    split <;> exact a
  | cons d s ih =>
    exact ⟨⟨some (k.delta i z d),rfl,trivial,ih _ _ h⟩,
      ⟨some (k.delta i z d),rfl,trivial,ih _ _ h⟩⟩

theorem all_fit (k : Single) (a : Palette (seed k).length) :
    (∀ i, Holds (comp k i) (candidate k a) none) ∧ ¬Holds N (candidate k a) Kind.apex :=
  ⟨fun i => ⟨some (k.start i),⟨rfl,rfl⟩,body_fit k i _ _ _ ((k.sole _).mpr rfl i)⟩,
    member_rejects _ _⟩

end ClockTree.BasisCase

/-! ### Cards -/

namespace ClockTree.BasisCase
variable {k : Single} {X : Marked}
theorem graph_cover (h : GraphFit k X) :
    ∃ a, ∀ Y : Marked, Maps X Y → sat (candidate k a) Y := by
  obtain ⟨a,x,hx,hit⟩ := graph_hit h
  refine ⟨a,?_⟩
  rintro Y ⟨p,hp⟩
  exact ⟨p.f x,hp x hx,p.holds _ hit⟩

def sample (k : Single) (a : Palette (seed k).length) :=
  pointed (demo (seed k).length (padded a)) none

theorem sample_exact (k : Single) (a b : Palette (seed k).length) :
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

def full (k : Single) (a : Palette (seed k).length) : Deck :=
  fork false (fun _ : Unit => tree (seed k) (padded a)) (fun _ _ => False)

theorem full_realizes (k : Single) (a : Palette (seed k).length) (D : Frame) (x : D.V) :
    Realizes (full k a) D x ↔ Holds D (candidate k a) x := by
  rw [full,fork_realizes]
  constructor
  · intro p
    obtain ⟨y,e,_,h⟩ := p ()
    exact ⟨y,e,(tree_realizes _ _ _ _).mp h⟩
  · rintro ⟨y,e,h⟩ _
    exact ⟨y,e,fun _ => False.elim,(tree_realizes _ _ _ _).mpr h⟩

def treeQuery (k : Single) (a : Palette (seed k).length) :=
  pointed (full k a).db (full k a).pt

theorem treeQuery_maps (k : Single) (a : Palette (seed k).length) (Y : Marked) :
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

theorem treeQuery_fits (k : Single) (a : Palette (seed k).length) :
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

def Cover (k : Single) (Q D : Marked → Prop) (B : Finset Marked) :=
  (∀ X ∈ B, Q X ∧ GraphFit k X) ∧
  ∀ X, Q X → GraphFit k X → ∃ Y ∈ B, included D X Y

def Irredundant (k : Single) (Q D : Marked → Prop) (B : Finset Marked) :=
  Cover k Q D B ∧ ∀ C : Finset Marked, C ⊆ B → Cover k Q D C → C = B

open Classical in
noncomputable def forest (k : Single) := Finset.univ.image (treeQuery k)

def Capacity (k : Single) (Q D : Marked → Prop) : Prop :=
  Irredundant k Q D (forest k) ∧ (forest k).card = amount k ∧
  (∀ B, Cover k Q D B → amount k ≤ B.card) ∧
  (∀ B, Irredundant k Q D B → B.card = amount k)

variable {k : Single} {Q D : Marked → Prop} {B : Finset Marked} {X Y Z : Marked}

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

theorem boolean_exact (k : Single) : Capacity k boolean boolean :=
  graph_capacity (fun a => (full k a).fin) (fun _ => demo_finite _ _)

theorem unary_exact (k : Single) : Capacity k unary unary :=
  graph_capacity (fun a => ⟨(full k a).fin,(full k a).pt,rfl,fun _ h => h⟩)
    (fun _ => ⟨demo_finite _ _,none,rfl,fun _ h => h⟩)

end ClockTree.BasisCase

/-! ### Layouts -/

namespace Packet
variable {q : ℕ} [NeZero q]

inductive Cmd
| probe | next | read | prev | idle | check | close | turn | commit
deriving DecidableEq

abbrev Tokens := List Cmd

def cmd : Cmd ≃ Fin 9 where
  toFun
    | .probe => 0
    | .next => 1
    | .read => 2
    | .prev => 3
    | .idle => 4
    | .check => 5
    | .close => 6
    | .turn => 7
    | .commit => 8
  invFun
    | 0 => .probe
    | 1 => .next
    | 2 => .read
    | 3 => .prev
    | 4 => .idle
    | 5 => .check
    | 6 => .close
    | 7 => .turn
    | 8 => .commit
  left_inv c := by cases c <;> rfl
  right_inv := by decide

structure Addr (q : ℕ) where
  digits : ZMod q → ZMod q

def columns (q : ℕ) : List (ZMod q) := (List.range q).map Nat.cast

theorem all_columns (i : ZMod q) : i ∈ columns q :=
  List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.val_lt,i.natCast_zmod_val⟩

def code (f : Addr q) (js : List (ZMod q)) := js.map (fun i => (f.digits i).val)

def key (f : Addr q) := code f (columns q)

theorem key_unique : Function.Injective (key (q:=q)) := by
  rintro ⟨f⟩ ⟨g⟩ h
  congr 1
  funext j
  have t := (List.map_inj_left.mp h) j (all_columns j)
  exact ZMod.val_injective _ t

instance : LinearOrder (Addr q) := LinearOrder.lift' key key_unique

def digitsEquiv (q : ℕ) : Addr q ≃ (ZMod q → ZMod q) :=
  ⟨Addr.digits,Addr.mk,fun _ => rfl,fun _ => rfl⟩

noncomputable instance : Fintype (Addr q) := Fintype.ofEquiv _ (digitsEquiv q).symm

theorem space (q : ℕ) [NeZero q] : Fintype.card (Addr q) = q^q := by
  rw [Fintype.card_congr (digitsEquiv q)]
  simp [ZMod.card]

noncomputable def order (q : ℕ) [NeZero q] : Fin (q^q) ≃o Addr q :=
  Fintype.orderIsoFinOfCardEq _ (space q)

def sign {α : Type} [LinearOrder α] (x y : α) : Ordering :=
  if x<y then .lt else if x=y then .eq else .gt

theorem sign_lt {α : Type} [LinearOrder α] {x y : α} (h : x<y) : sign x y = .lt :=
  if_pos h

theorem sign_gt {α : Type} [LinearOrder α] {x y : α} (h : y<x) : sign x y = .gt := by
  rw [sign,if_neg (not_lt.mpr h.le),if_neg h.ne']

theorem sign_eq {α : Type} [LinearOrder α] (x : α) : sign x x = .eq := by simp [sign]

omit [NeZero q] in
theorem lex (f g : Addr q) (j : ZMod q) (js : List (ZMod q)) :
    sign (code f (j::js)) (code g (j::js)) =
    if (f.digits j).val < (g.digits j).val then .lt
    else if (g.digits j).val < (f.digits j).val then .gt
    else sign (code f js) (code g js) := by
  rcases lt_trichotomy (f.digits j).val (g.digits j).val with h|h|h
  · rw [if_pos h]
    exact sign_lt (List.Lex.rel h)
  · rw [if_neg (by omega),if_neg (by omega)]
    change sign ((f.digits j).val :: code f js) ((g.digits j).val :: code g js) =
      sign (code f js) (code g js)
    rw [h]
    rcases lt_trichotomy (code f js) (code g js) with a|a|a
    · rw [sign_lt a]
      exact sign_lt (List.Lex.cons a)
    · rw [a,sign_eq,sign_eq]
    · rw [sign_gt a]
      exact sign_gt (List.Lex.cons a)
  · rw [if_neg (by omega),if_pos h]
    exact sign_gt (List.Lex.rel h)

theorem sign_key (f g : Addr q) : sign (key f) (key g) = sign f g := by
  rcases lt_trichotomy f g with h|h|h
  · exact (sign_lt (show key f < key g from h)).trans (sign_lt h).symm
  · rw [h,sign_eq,sign_eq]
  · exact (sign_gt (show key g < key f from h)).trans (sign_gt h).symm

inductive Slot (q : ℕ)
| literal (c : Cmd)
| pulse (j : ZMod q) (n : ℕ)

abbrev Layout (q : ℕ) := List (Slot q)

def render (g : Addr q) : Slot q → Cmd
  | .literal c => c
  | .pulse j n => if n<(g.digits j).val then .prev else .idle

def row (j : ZMod q) : Layout q :=
  List.replicate j.val (.literal .next) ++ [.literal .read] ++
  (List.range q).map (.pulse j ·) ++ [.literal .check]

def pass (q : ℕ) [NeZero q] : Layout q :=
  [.literal .probe] ++ (columns q).flatMap row ++ [.literal .close,.literal .turn]

def times (q : ℕ) [NeZero q] : ℕ → Layout q
  | 0 => []
  | n+1 => pass q ++ times q n

def shape (q : ℕ) [NeZero q] := times q q

def packet (g : Addr q) := (shape q).map (render g) ++ [.commit]

theorem row_len (j : ZMod q) : (row j).length ≤ 2*q+2 := by
  simp only [row,List.length_append,List.length_map,List.length_replicate,
    List.length_range,List.length_cons,List.length_nil]
  have := j.val_lt
  omega

theorem block_len (js : List (ZMod q)) : (js.flatMap row).length ≤ js.length * (2*q+2) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul js.length]
    have := row_len j
    omega

theorem shape_len (q : ℕ) [NeZero q] : (shape q).length ≤ q * (q*(2*q+2)+3) := by
  have hp : (pass q).length ≤ q*(2*q+2)+3 := by
    have h := block_len (columns q)
    rw [show (columns q).length=q by simp [columns]] at h
    simp only [pass,List.length_append,List.length_nil,List.length_cons]
    omega
  suffices ∀ n, (times q n).length ≤ n*(q*(2*q+2)+3) from this q
  intro n
  induction n with
  | zero => simp [times]
  | succ n ih =>
    rw [times,List.length_append,Nat.succ_mul]
    omega

end Packet

/-! ### Row -/

namespace Packet
variable {q : ℕ} [NeZero q]

inductive Cell (q : ℕ)
| data (o : Option Ordering) (z : ZMod q)
| temp (z : ZMod q)
| latch (o : Ordering)
| dead

open Cell Cmd

def applyDigit (last : Bool) (o : Ordering) (x : ZMod q) : Cell q :=
  match o with
  | .lt => if last=false ∧ x.val+1=q then data none 0 else dead
  | .eq => if x.val+1<q then data none (x+1) else dead
  | .gt => data none x

def step (f : Addr q) (last : Bool) : Cell q → Cmd → Cell q
  | data none z, probe => if z = 0 then temp 0 else data none z
  | temp z, next => temp (z+1)
  | temp z, Cmd.read => temp (f.digits z)
  | temp z, prev => if z.val=0 then latch .lt else temp ((z.val-1:ℕ) : ZMod q)
  | temp z, check => if z.val=0 then temp 0 else latch .gt
  | temp _, close => data (some .eq) 0
  | latch o, close => data (some o) 0
  | data o z, turn => data o (z+1)
  | data (some o) z, commit => applyDigit last o z
  | x, _ => x

def run (f : Addr q) (l : Bool) (x : Cell q) (w : Tokens) := w.foldl (step f l) x

variable (f g : Addr q) (l : Bool)

omit [NeZero q] in
theorem cat (x : Cell q) (v w : Tokens) :
    run f l x (v ++ w) = run f l (run f l x v) w := List.foldl_append

omit [NeZero q] in
theorem cons (x : Cell q) (a : Cmd) (w : Tokens) :
    run f l x (a::w) = run f l (step f l x a) w := rfl

omit [NeZero q] in
theorem stays (x : Cell q) (a : Cmd) (b : step f l x a=x) (n : ℕ) :
    run f l x (List.replicate n a) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,cons,b,ih]

omit [NeZero q] in
theorem dead_run (w : Tokens) : run f l dead w = dead := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih

omit [NeZero q] in
theorem position (z : ZMod q) (n : ℕ) :
    run f l (temp z) (List.replicate n Cmd.next) = temp (z+(n : ZMod q)) := by
  induction n generalizing z with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,cons,step,ih,Nat.cast_succ]
    congr 1
    ring

omit [NeZero q] in
theorem descent (a n : ℕ) (small : a<q) :
    run f l (temp (a : ZMod q)) (List.replicate n Cmd.prev) =
    if a<n then latch .lt else temp ((a-n:ℕ) : ZMod q) := by
  induction n generalizing a with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,cons,step,ZMod.val_natCast_of_lt small]
    by_cases z : a=0
    · rw [if_pos z,stays _ _ _ _ rfl,if_pos (by omega)]
    · rw [if_neg z,ih _ (by omega),show a-1-n=a-(n+1) by omega]
      simp only [show a-1<n ↔ a<n+1 by omega]

omit [NeZero q] in
theorem pulse_eq (j : ZMod q) (n : ℕ) :
    ((List.range n).map (Slot.pulse j)).map (render g) =
    List.replicate (min (g.digits j).val n) Cmd.prev ++
    List.replicate (n-(g.digits j).val) Cmd.idle := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,ih]
    simp only [List.map_cons,List.map_nil,render]
    by_cases e : n<(g.digits j).val
    · rw [if_pos e,min_eq_right e.le,min_eq_right e,
        show n-(g.digits j).val=0 by omega,show n+1-(g.digits j).val=0 by omega]
      simp only [List.replicate_zero,List.append_nil,List.replicate_succ']
    · rw [if_neg e,min_eq_left (by omega),min_eq_left (by omega),
        show n+1-(g.digits j).val=n-(g.digits j).val+1 by omega,
        List.append_assoc,List.replicate_succ']

theorem row_eq (j : ZMod q) :
    (row j).map (render g) = List.replicate j.val Cmd.next ++ [Cmd.read] ++
    (List.replicate (g.digits j).val Cmd.prev ++ List.replicate (q-(g.digits j).val) Cmd.idle)
      ++ [Cmd.check] := by
  rw [row,List.map_append,List.map_append,List.map_append,pulse_eq,
    min_eq_left (g.digits j).val_lt.le,List.map_replicate]
  rfl

theorem skip_row (x : Cell q) (j : ZMod q) (a : step f l x Cmd.next=x)
    (b : step f l x Cmd.read=x) (c : step f l x Cmd.prev=x)
    (d : step f l x Cmd.check=x) (e : step f l x Cmd.idle=x) :
    run f l x ((row j).map (render g))=x := by
  rw [row_eq,cat,cat,cat,cat,stays _ _ _ _ a]
  rw [show run f l x [Cmd.read] = x from b,stays _ _ _ _ c,stays _ _ _ _ e]
  exact d

theorem row_read (j : ZMod q) :
    run f l (temp 0) ((row j).map (render g)) =
      if (f.digits j).val < (g.digits j).val then latch .lt
      else if (g.digits j).val < (f.digits j).val then latch .gt else temp 0 := by
  rw [row_eq,cat,cat,cat,cat,position,zero_add,ZMod.natCast_zmod_val]
  rw [show run f l (temp j) [Cmd.read] = temp (f.digits j) from rfl]
  have hr := descent f l (f.digits j).val (g.digits j).val (f.digits j).val_lt
  rw [ZMod.natCast_zmod_val] at hr
  rw [hr]
  split
  · rw [stays _ _ _ _ rfl]
    rfl
  · rw [stays _ _ _ _ rfl]
    change step f l (temp (((f.digits j).val-(g.digits j).val:ℕ) : ZMod q)) Cmd.check = _
    rw [step,ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le ..) (f.digits j).val_lt)]
    split <;> split <;> first | rfl | omega

end Packet

/-! ### Compare -/

namespace Packet
open Cell
variable {q : ℕ} [NeZero q] (f g : Addr q) (l : Bool)

def line (g : Addr q) (js : List (ZMod q)) := (js.flatMap row).map (render g)

theorem rest (x : Cell q) (js : List (ZMod q))
    (a : step f l x Cmd.next=x) (b : step f l x Cmd.read=x) (c : step f l x Cmd.prev=x)
    (d : step f l x Cmd.check=x) (e : step f l x Cmd.idle=x) :
    run f l x (line g js)=x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [line,List.flatMap_cons,List.map_append,cat,skip_row f g l x j a b c d e]
    exact ih

def flag : Ordering → Cell q
  | .eq => temp 0
  | .lt => latch .lt
  | .gt => latch .gt

theorem compare_rows (js : List (ZMod q)) :
    run f l (temp 0) (line g js)=flag (sign (code f js) (code g js)) := by
  induction js with
  | nil => rw [show code f [] = code g [] from rfl,sign_eq];rfl
  | cons j js ih =>
    rw [line,List.flatMap_cons,List.map_append,cat,row_read,lex]
    split
    · exact rest _ _ _ _ _ rfl rfl rfl rfl rfl
    · split
      · exact rest _ _ _ _ _ rfl rfl rfl rfl rfl
      · exact ih

theorem read_all :
    run f l (temp 0) (line g (columns q))=flag (sign f g) := by
  rw [compare_rows,←sign_key]; rfl

def mark (a : Ordering) (b : Bool) := if b=true then some a else none

theorem sweep (b : Bool) (z : ZMod q) :
    run f l (data (mark (sign f g) b) z) ((pass q).map (render g)) =
      data (mark (sign f g) (decide (b=true ∨ z=0))) (z+1) := by
  rw [pass,List.map_append,List.map_append,cat,cat]
  change run f l (run f l (step f l (data (mark (sign f g) b) z) .probe) (line g (columns q)))
    [.close,.turn] = _
  cases b
  · rw [show mark (sign f g) false = none from rfl,step]
    by_cases e : z=0
    · rw [if_pos e,read_all,e]
      simp only [or_true,decide_true]
      cases sign f g <;> rfl
    · rw [if_neg e,rest f g l _ _ rfl rfl rfl rfl rfl]
      simp only [e,or_false,Bool.false_eq_true,decide_false]
      rfl
  · rw [show mark (sign f g) true = some (sign f g) from rfl,
      show step f l (data (some (sign f g)) z) .probe = data (some (sign f g)) z from rfl,
      rest f g l _ _ rfl rfl rfl rfl rfl]
    simp only [true_or,decide_true]
    rfl

theorem tour (n : ℕ) (z : ZMod q) (b : Bool) :
    ∃ a : Bool, run f l (data (mark (sign f g) b) z) ((times q n).map (render g)) =
        data (mark (sign f g) a) (z+(n : ZMod q)) ∧
      (a=true ↔ b=true ∨ ∃ j : ℕ,j<n ∧ z+(j : ZMod q)=0) := by
  induction n generalizing z b with
  | zero => exact ⟨b,by simp [times,run],by simp⟩
  | succ n ih =>
    rw [times,List.map_append,cat,sweep]
    obtain ⟨a,e,h⟩ := ih (z+1) (decide (b=true ∨ z=0))
    refine ⟨a,?_,?_⟩
    · rw [e,Nat.cast_succ]
      congr 1
      ring
    · rw [h,decide_eq_true_eq]
      constructor
      · rintro ((p|p)|⟨j,hj,u⟩)
        · exact .inl p
        · exact .inr ⟨0,Nat.zero_lt_succ _,by simpa using p⟩
        · refine .inr ⟨j+1,Nat.succ_lt_succ hj,?_⟩
          rw [Nat.cast_succ,add_comm (j : ZMod q),←add_assoc]
          exact u
      · rintro (p|⟨_|j,hj,u⟩)
        · exact .inl (.inl p)
        · exact .inl (.inr (by simpa using u))
        · refine .inr ⟨j,Nat.lt_of_succ_lt_succ hj,?_⟩
          rw [Nat.cast_succ,add_comm (j : ZMod q),←add_assoc] at u
          exact u

theorem comparison (z : ZMod q) :
    run f l (data none z) ((shape q).map (render g)) =
      data (some (sign f g)) z := by
  obtain ⟨a,e,h⟩ := tour f g l q z false
  have found : ∃ j : ℕ,j<q ∧ z+(j : ZMod q)=0 :=
    ⟨(-z).val,(-z).val_lt,by rw [ZMod.natCast_zmod_val,add_neg_cancel]⟩
  rw [h.mpr (.inr found),ZMod.natCast_self,add_zero] at e
  exact e

theorem packet_read (z : ZMod q) :
    run f l (data none z) (packet g) = applyDigit l (sign f g) z := by
  rw [packet,cat,comparison]
  rfl

end Packet

/-! ### Gate -/

namespace Packet

variable {q : ℕ} [NeZero q]

def test (i : ZMod q) (d : ZMod q) : Slot q → Cmd → Prop
  | .literal a, c => a=c
  | .pulse j n, c => i=j → (if n<d.val then Cmd.prev else Cmd.idle)=c

def matchesAt (i d : ZMod q) : Layout q → Tokens → Prop
  | [], [] => True
  | a::as, c::cs => test i d a c ∧ matchesAt i d as cs
  | _, _ => False

omit [NeZero q] in
theorem equal_len (i d : ZMod q) (u : Layout q) (v : Tokens) (h : matchesAt i d u v) :
    u.length = v.length := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | contradiction
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons c v => exact congrArg Nat.succ (ih v h.2)

omit [NeZero q] in
theorem rowwise (f : Addr q) (u : Layout q) (v : Tokens) :
    (∀ i, matchesAt i (f.digits i) u v) ↔ u.map (render f) = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [matchesAt]
  | cons a u ih =>
    cases v with
    | nil => simp [matchesAt]
    | cons c v =>
      rw [List.map_cons,List.cons.injEq,←ih]
      simp only [matchesAt,forall_and]
      have eq : (∀ i, test i (f.digits i) a c) ↔ render f a=c := by
        cases a with
        | literal x => simp [test,render]
        | pulse j n =>
          refine ⟨fun h => h j rfl,?_⟩
          intro e i r
          subst i
          exact e
      rw [eq]

abbrev Tail (T : Layout q) := {u : Layout q // ∃ w, w++u=T}

variable {T : Layout q}

def startT (T : Layout q) : Tail T := ⟨T,[],rfl⟩

omit [NeZero q] in
theorem tail_len {u : Layout q} (h : ∃ w,w++u=T) : u.length ≤ T.length := by
  obtain ⟨w,rfl⟩ := h
  simp

omit [NeZero q] in
theorem skip {u : Layout q} {a : Slot q} (h : ∃ w, w++a::u=T) : ∃ w,w++u=T := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨w++[a],by simp⟩

def keyT (u : Tail T) : Fin (T.length+1) := ⟨u.val.length,Nat.lt_succ_of_le (tail_len u.2)⟩

omit [NeZero q] in
theorem keyT_inj : Function.Injective (keyT (T:=T)) := by
  rintro ⟨u,w,h⟩ ⟨v,z,e⟩ k
  have m : u.length=v.length := congrArg Fin.val k
  have g : w.length=z.length := by
    have n := congrArg List.length (h.trans e.symm)
    simp only [List.length_append] at n
    omega
  apply Subtype.ext
  exact List.append_inj_right (h.trans e.symm) g

abbrev Gate (T : Layout q) := Tail T × Set (ZMod q)

theorem gate_bound (T : Layout q) : Nat.card (Gate T) ≤ (T.length+1)*2^q := by
  let j : Gate T → Fin (T.length+1) × Set (ZMod q) := fun x => (keyT x.1,x.2)
  have u : Function.Injective j :=
    fun x y e => Prod.ext (keyT_inj (congrArg Prod.fst e)) (show x.2=y.2 from congrArg (fun t : Fin (T.length+1) × Set (ZMod q) => t.2) e)
  have h := Nat.card_le_card_of_injective j u
  rw [Nat.card_eq_fintype_card (α:=Fin (T.length+1) × Set (ZMod q))] at h
  simpa [ZMod.card] using h

theorem gate_finite (T : Layout q) : Finite (Gate T) := by
  have h := Finite.of_injective _ (keyT_inj (T:=T))
  exact inferInstanceAs (Finite (Tail T × Set (ZMod q)))

def gate0 (T : Layout q) : Gate T := (startT T,Set.univ)

def gateWin (u : Gate T) := u.1.val=T ∧ u.2.Nonempty

open Classical in
noncomputable def shift (i : ZMod q) : Gate T → Cmd → Gate T
  | (⟨[],_⟩,s),c => if c=Cmd.commit ∧ s.Nonempty then gate0 T else (startT T,∅)
  | (⟨a::xs,h⟩,s),c => (⟨xs,skip h⟩,{d | d ∈ s ∧ test i d a c})

def recognizes (i : ZMod q) (x : Gate T) (w : Tokens) : Prop := gateWin (w.foldl (shift i) x)

omit [NeZero q] in
theorem empty_fails (i : ZMod q) (x : Tail T) (w : Tokens) :
    ¬ recognizes i (x,∅) w := by
  induction w generalizing x with
  | nil => exact fun h => h.2.elim (fun _ h => h)
  | cons a w ih =>
    obtain ⟨_|⟨u,x⟩,h⟩ := x
    · rw [recognizes,List.foldl_cons,shift,if_neg (by simp)]
      exact ih _
    · have e : ({d | d ∈ (∅ : Set (ZMod q)) ∧ test i d u a}) = (∅ : Set (ZMod q)) := by
        funext d; exact propext ⟨And.left,False.elim⟩
      rw [recognizes,List.foldl_cons,shift,e]
      exact ih _

omit [NeZero q] in
theorem framed (i : ZMod q) (xs : Layout q) (h : ∃ z,z++xs=T) (s : Set (ZMod q))
    (w : Tokens) :
    recognizes i (⟨xs,h⟩,s) w ↔
      (w=[] ∧ xs=T ∧ s.Nonempty) ∨
      ∃ u v, w=u++Cmd.commit::v ∧ (∃ d ∈ s, matchesAt i d xs u) ∧
        recognizes i (gate0 T) v := by
  induction xs generalizing w s with
  | nil =>
    cases w with
    | nil =>
      refine ⟨fun k => .inl ⟨rfl,k⟩,?_⟩
      rintro (⟨_,k⟩|⟨u,v,e,_⟩)
      · exact k
      · simp at e
    | cons c w =>
      rw [recognizes,List.foldl_cons,shift]
      split
      · rename_i good
        refine ⟨fun k => .inr ⟨[],w,by simp [good.1],good.2.imp (fun _ a => ⟨a,trivial⟩),k⟩,?_⟩
        rintro (⟨e,_⟩|⟨u,v,e,⟨d,_,hd⟩,k⟩)
        · contradiction
        cases u with
        | nil => exact (List.cons.inj e).2.symm ▸ k
        | cons _ _ => contradiction
      · rename_i bad
        refine ⟨fun k => (empty_fails i _ _ k).elim,?_⟩
        rintro (⟨e,_⟩|⟨u,v,e,⟨d,hd,ok⟩,_⟩)
        · contradiction
        cases u with
        | nil => exact (bad ⟨(List.cons.inj e).1,d,hd⟩).elim
        | cons _ _ => contradiction
  | cons a xs ih =>
    cases w with
    | nil =>
      refine ⟨fun k => .inl ⟨rfl,k⟩,?_⟩
      rintro (⟨_,k⟩|⟨u,v,e,_⟩)
      · exact k
      · simp at e
    | cons c w =>
      have neq : xs≠T := fun e => by
        have l := tail_len h
        rw [List.length_cons,←e] at l
        omega
      rw [show recognizes i (⟨a::xs,h⟩,s) (c::w) ↔
          recognizes i (⟨xs,skip h⟩,{d | d ∈ s ∧ test i d a c}) w from Iff.rfl,ih (skip h) {d | d ∈ s ∧ test i d a c} w]
      constructor
      · rintro (⟨_,e,_⟩|⟨u,v,e,⟨d,⟨hd,k⟩,ok⟩,g⟩)
        · contradiction
        exact .inr ⟨c::u,v,by rw [e];rfl,⟨d,hd,k,ok⟩,g⟩
      · rintro (⟨e,_⟩|⟨u,v,e,⟨d,hd,k⟩,g⟩)
        · contradiction
        cases u with
        | nil => contradiction
        | cons b u =>
          rw [List.cons_append] at e
          obtain ⟨rfl,rfl⟩ := List.cons.inj e
          exact .inr ⟨u,v,rfl,⟨d,⟨hd,k.1⟩,k.2⟩,g⟩

end Packet

/-! ### Parse -/

namespace Packet
variable {q : ℕ} [NeZero q]

def gates (q : ℕ) [NeZero q] (w : Tokens) := ∀ i, recognizes i (gate0 (shape q)) w

theorem prepend (g : Addr q) {w : Tokens} (ok : gates q w) : gates q (packet g ++ w) := by
  intro i
  apply (framed i (shape q) ⟨[],rfl⟩ Set.univ _).mpr
  exact .inr ⟨_,w,by rw [packet,List.append_assoc];rfl,⟨g.digits i,Set.mem_univ _,
    (rowwise g _ _).mpr rfl i⟩,ok i⟩

theorem unframe {w : Tokens} (ne : w≠[]) (ok : gates q w) :
    ∃ g : Addr q, ∃ v, w=packet g++v ∧ gates q v := by
  have one (i : ZMod q) :
      ∃ u v, w=u++Cmd.commit::v ∧ (∃ d, matchesAt i d (shape q) u) ∧
        recognizes i (gate0 (shape q)) v := by
    obtain ⟨u,v,e,⟨d,_,k⟩,g⟩ :=
      ((framed i (shape q) ⟨[],rfl⟩ Set.univ w).mp (ok i)).resolve_left (fun z => ne z.1)
    exact ⟨u,v,e,⟨d,k⟩,g⟩
  obtain ⟨u,v,e,⟨d,k⟩,_⟩ := one 0
  have each (i : ZMod q) :
      (∃ d, matchesAt i d (shape q) u) ∧ recognizes i (gate0 (shape q)) v := by
    obtain ⟨a,b,t,⟨d',k'⟩,f'⟩ := one i
    have sz := (equal_len _ _ _ _ k).symm.trans (equal_len _ _ _ _ k')
    have l := List.append_inj_left (e.symm.trans t) sz
    have r := (List.cons.inj (List.append_inj_right (e.symm.trans t) sz)).2
    subst a b
    exact ⟨⟨d',k'⟩,f'⟩
  choose z hz using fun i => (each i).1
  let g : Addr q := ⟨z⟩
  have matchall := (rowwise g _ _).mp hz
  exact ⟨g,v,by rw [packet,matchall,List.append_assoc,e];rfl,fun i => (each i).2⟩

theorem legal_packets (w : Tokens) : gates q w ↔ ∃ us : List (Addr q), us.flatMap packet=w := by
  constructor
  · intro h
    induction w using WellFounded.induction (measure (List.length (α:=Cmd))).wf with
    | h w ih =>
      by_cases e : w=[]
      · exact ⟨[],e.symm⟩
      obtain ⟨g,v,r,k⟩ := unframe e h
      have lt : v.length<w.length := by
        rw [r,packet,List.length_append,List.length_append,List.length_cons]
        omega
      obtain ⟨us,b⟩ := ih v lt k
      exact ⟨g::us,by rw [List.flatMap_cons,b,r]⟩
  · rintro ⟨us,rfl⟩
    induction us with
    | nil => exact fun _ => ⟨rfl,0,Set.mem_univ _⟩
    | cons g us ih => rw [List.flatMap_cons]; exact prepend g ih

end Packet

/-! ### Odo -/

namespace Packet
open Finset
variable {q k : ℕ} [NeZero q]

abbrev Digits (q k : ℕ) := Fin k → ZMod q

def full (x : Digits q k) := ∀ i, (x i).val+1=q

def allowed (x : Digits q k) (j : Fin k) :=
  (x j).val+1<q ∧ ∀ i, i<j → (x i).val+1=q

def increment (x : Digits q k) (j i : Fin k) : ZMod q :=
  if i<j then 0 else if i=j then x i+1 else x i

def value (x : Digits q k) := ∑ i, (x i).val*q^i.val

theorem geom (q m : ℕ) [NeZero q] : (∑ i ∈ range m, (q-1)*q^i)+1=q^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,add_right_comm,ih,pow_succ,←one_mul (q^m)]
    have h : q-1+1=q := Nat.sub_add_cancel (NeZero.pos q)
    calc
      _ = (q-1+1)*q^m := by ring
      _ = _ := by rw [h,one_mul,Nat.mul_comm]

theorem geomFin (q k : ℕ) [NeZero q] (m : ℕ) (h : m≤k) :
    (∑ i : Fin k, if i.val<m then (q-1)*q^i.val else 0)+1=q^m := by
  rw [←geom q m,←sum_filter]
  congr 1
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ j _ e
    exact Fin.ext e
  · intro i hi
    exact ⟨⟨i,(mem_range.mp hi).trans_le h⟩,mem_filter.mpr ⟨mem_univ _,mem_range.mp hi⟩,rfl⟩
  · intros; rfl

theorem max_value (q k : ℕ) [NeZero q] : (∑ i : Fin k, (q-1)*q^i.val)+1=q^k := by
  simpa only [Fin.isLt,if_true] using geomFin q k k le_rfl

theorem bounded (x : Digits q k) : value x+1 ≤ q^k := by
  rw [←max_value]
  exact Nat.succ_le_succ (sum_le_sum (fun i _ => Nat.mul_le_mul_right _
    (show (x i).val ≤ q-1 by have := (x i).val_lt; omega)))

theorem done (x : Digits q k) (h : full x) : value x+1=q^k := by
  have e (i : Fin k) : (x i).val=q-1 := by have := h i; omega
  simpa only [value,e] using (max_value q k)

theorem up (x : ZMod q) (h : x.val+1<q) : (x+1).val=x.val+1 := by
  simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using ZMod.val_natCast_of_lt h

theorem advanced (x : Digits q k) (j : Fin k) (h : allowed x j) :
    value (increment x j) = value x + 1 := by
  have each (i : Fin k) :
      (increment x j i).val*q^i.val + (if i.val<j.val then (q-1)*q^i.val else 0) =
      (x i).val*q^i.val + if i=j then q^j.val else 0 := by
    rcases lt_trichotomy i j with p|p|p
    · have e : (x i).val=q-1 := by have := h.2 i p; omega
      rw [increment,if_pos p,if_pos (show i.val<j.val from p),if_neg p.ne,e]
      simp
    · subst i
      simp only [increment,lt_self_iff_false,if_false,if_true,up (x j) h.1,add_zero]
      ring
    · rw [increment,if_neg (not_lt.mpr p.le),if_neg p.ne',if_neg (show ¬i.val<j.val from not_lt.mpr p.le),
        if_neg p.ne']
  have e := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => each i)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq' _ j (fun _ => q^j.val),if_pos (mem_univ j)] at e
  have a := geomFin q k j.val j.isLt.le
  unfold value
  omega

omit [NeZero q] in
theorem one_step (x : Digits q k) (a b : Fin k) (ha : allowed x a) (hb : allowed x b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (ha.1.ne (hb.2 _ h)).elim
  · exact h
  · exact (hb.1.ne (ha.2 _ h)).elim

theorem progress (x : Digits q k) : full x ∨ ∃ j, allowed x j := by
  by_cases h : full x
  · exact .inl h
  right
  unfold full at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  let S := univ.filter fun j => (x j).val+1<q
  have nz : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,by have := (x i).val_lt;omega⟩⟩
  refine ⟨S.min' nz,(mem_filter.mp (S.min'_mem nz)).2,?_⟩
  intro a ha
  by_contra bad
  have e : a ∈ S := mem_filter.mpr ⟨mem_univ _,by have := (x a).val_lt;omega⟩
  exact ha.not_ge (S.min'_le _ e)

variable (loc : Fin k → Addr q)

def legal : Digits q k → List (Addr q) → Prop
  | x,[] => full x
  | x,g::gs => ∃ j, g=loc j ∧ allowed x j ∧ legal (increment x j) gs

theorem unique_run (n : ℕ) (x : Digits q k) (e : n+value x+1=q^k) :
    ∃ us : List (Addr q), us.length=n ∧ ∀ vs, legal loc x vs ↔ vs=us := by
  induction n generalizing x with
  | zero =>
    have h : full x := (progress x).resolve_right (by
      rintro ⟨j,a⟩
      have t := bounded (increment x j)
      rw [advanced x j a] at t
      omega)
    refine ⟨[],rfl,fun vs => ⟨?_,?_⟩⟩
    · cases vs with
      | nil => intro; rfl
      | cons g v =>
        rintro ⟨j,_,a,_⟩
        exact (a.1.ne (h j)).elim
    · rintro rfl
      exact h
  | succ n ih =>
    obtain ⟨j,a⟩ := (progress x).resolve_left (fun h => by have := done x h;omega)
    obtain ⟨us,sz,k0⟩ := ih (increment x j) (by rw [advanced x j a];omega)
    refine ⟨loc j::us,by simp [sz],fun vs => ⟨?_,?_⟩⟩
    · cases vs with
      | nil => intro h; exact (a.1.ne ((show full x from h) j)).elim
      | cons g v =>
        rintro ⟨b,rfl,p,t⟩
        obtain rfl := one_step x j b a p
        rw [(k0 _).mp t]
    · rintro rfl
      exact ⟨j,rfl,a,(k0 _).mpr rfl⟩

theorem counter :
    ∃ us : List (Addr q), us.length+1=q^k ∧ ∀ vs, legal loc (fun _ => 0) vs ↔ vs=us := by
  have h : q^k-1+value (fun _ : Fin k => (0:ZMod q))+1=q^k := by
    simp only [value,ZMod.val_zero,zero_mul,sum_const_zero,add_zero]
    exact Nat.sub_add_cancel (Nat.pow_pos (NeZero.pos q))
  obtain ⟨u,sz,a⟩ := unique_run loc _ _ h
  exact ⟨u,by rw [sz]; exact Nat.sub_add_cancel (Nat.pow_pos (NeZero.pos q)),a⟩

end Packet

/-! ### Assemble -/

namespace Packet
variable {q k : ℕ} [NeZero q]

noncomputable def loc (h : k≤q^q) (i : Fin k) : Addr q :=
  order q ⟨i.val,i.isLt.trans_le h⟩

def last (i : Fin k) := decide (i.val+1=k)

theorem lt_iff (h : k≤q^q) (i j : Fin k) : loc h i < loc h j ↔ i<j :=
  (order q).lt_iff_lt

theorem inside (h : k≤q^q) (ne : 0<k) (g : Addr q) :
    (∃ j, g=loc h j) ∨ ∃ i, last i=true ∧ loc h i < g := by
  obtain ⟨a,rfl⟩ := (order q).surjective g
  by_cases e : a.val<k
  · exact .inl ⟨⟨_,e⟩,rfl⟩
  · let i : Fin k := ⟨k-1,by omega⟩
    have z : i.val=k-1 := rfl
    refine .inr ⟨i,decide_eq_true (by omega),(order q).strictMono ?_⟩
    change i.val<a.val
    omega

open Cell

def win : Cell q → Prop
  | data none z => z.val+1=q
  | _ => False

theorem forced (h : k≤q^q) (ne : 0<k) (g : Addr q) (x : Digits q k)
    (live : ∀ i, applyDigit (last i) (sign (loc h i) g) (x i) ≠ dead) :
    ∃ j, g=loc h j ∧ allowed x j := by
  rcases inside h ne g with ⟨j,rfl⟩|⟨i,e,a⟩
  · refine ⟨j,rfl,?_,?_⟩
    · have b := live j
      rw [sign_eq,applyDigit] at b
      exact Classical.byContradiction (fun r => b (if_neg r))
    · intro i lt
      have b := live i
      rw [sign_lt ((lt_iff h i j).mpr lt),applyDigit] at b
      exact Classical.byContradiction (fun r => b (if_neg (fun v => r v.2)))
  · have b := live i
    rw [sign_lt a,applyDigit,e,if_neg (by simp)] at b
    exact (b rfl).elim

theorem effect (h : k≤q^q) (x : Digits q k) (j : Fin k) (a : allowed x j) (i : Fin k) :
    run (loc h i) (last i) (data none (x i)) (packet (loc h j)) =
    data none (increment x j i) := by
  rw [packet_read,increment]
  rcases lt_trichotomy i j with p|p|p
  · have l : last i = false := by
      have hlt : i.val<j.val := p
      exact decide_eq_false (by omega)
    rw [sign_lt ((lt_iff h _ _).mpr p),applyDigit,if_pos ⟨l,a.2 _ p⟩,if_pos p]
  · subst i
    rw [sign_eq,applyDigit,if_pos a.1,if_neg (lt_irrefl _),if_pos rfl]
  · rw [sign_gt ((lt_iff h _ _).mpr p),applyDigit,if_neg (not_lt.mpr p.le),if_neg p.ne']

def accepts (h : k≤q^q) (x : Digits q k) (w : Tokens) :=
  ∀ i, win (run (loc h i) (last i) (data none (x i)) w)

theorem evaluated (h : k≤q^q) (ne : 0<k) (gs : List (Addr q)) (x : Digits q k) :
    accepts h x (gs.flatMap packet) ↔ legal (loc h) x gs := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons]
    constructor
    · intro s
      have lv (i : Fin k) : applyDigit (last i) (sign (loc h i) g) (x i) ≠ dead := by
        intro bad
        have e := s i
        rw [cat,packet_read,bad,dead_run] at e
        exact e
      obtain ⟨j,rfl,a⟩ := forced h ne g x lv
      refine ⟨j,rfl,a,(ih _).mp ?_⟩
      intro i
      have e := s i
      rwa [cat,effect h x j a i] at e
    · rintro ⟨j,rfl,a,s⟩ i
      rw [cat,effect h x j a i]
      exact (ih _).mpr s i

def language (h : k≤q^q) (w : Tokens) := gates q w ∧ accepts h (fun _ => 0) w

theorem packets_long (gs : List (Addr q)) : gs.length ≤ (gs.flatMap packet).length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,packet,List.length_append,List.length_cons]
    omega

theorem only_word (h : k≤q^q) (ne : 0<k) :
    ∃ w : Tokens, q^k ≤ w.length+1 ∧ ∀ u, language h u ↔ u=w := by
  obtain ⟨gs,sz,unique⟩ := counter (loc h)
  refine ⟨gs.flatMap packet,by rw [←sz]; exact Nat.succ_le_succ (packets_long gs),?_⟩
  intro u
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨us,rfl⟩ := (legal_packets u).mp a
    rw [(unique us).mp ((evaluated h ne us _).mp b)]
  · rintro rfl
    exact ⟨(legal_packets _).mpr ⟨gs,rfl⟩,(evaluated h ne gs _).mpr ((unique gs).mpr rfl)⟩

end Packet

/-! ### Recoding -/

namespace Addressed
namespace Binary

abbrev Bits := List Bool
abbrev Buffer (S : Type) (t : ℕ) := Option (S × Fin t)

variable {A S : Type} {t : ℕ} [NeZero t]

def code (e : A ≃ Fin t) (w : List A) : Bits :=
  w.flatMap (fun a => List.replicate (e a).val true ++ [false])

def decode (e : A ≃ Fin t) (c : Fin t) : Bits → Option (List A)
  | [] => if c.val = 0 then some [] else none
  | true::bs => if h : c.val+1 < t then decode e ⟨_,h⟩ bs else none
  | false::bs => (decode e 0 bs).map (List.cons (e.symm c))

def jump (e : A ≃ Fin t) (d : S → A → S) : Buffer S t → Bool → Buffer S t
  | none,_ => none
  | some (s,c),true => if h : c.val + 1 < t then some (s,⟨c.val+1,h⟩) else none
  | some (s,c),false => some (d s (e.symm c),0)

def finalTest (B : S → Prop) : Buffer S t → Prop
  | none => False
  | some (s,c) => c.val = 0 ∧ B s

def bin (e : A ≃ Fin t) (d : S → A → S) (B : S → Prop)
    (seed : Buffer S t) (bs : Bits) := finalTest B (bs.foldl (jump e d) seed)

theorem sink (e : A ≃ Fin t) (d : S → A → S) (B : S → Prop) (bs : Bits) :
    ¬ bin e d B none bs := by
  induction bs with
  | nil => exact fun h => h
  | cons b bs ih => exact ih

theorem exact_simulation (e : A ≃ Fin t) (d : S → A → S) (B : S → Prop)
    (s : S) (c : Fin t) (bs : Bits) :
    bin e d B (some (s,c)) bs ↔
      ∃ w, decode e c bs = some w ∧ B (w.foldl d s) := by
  induction bs generalizing c s with
  | nil =>
    change (c.val=0 ∧ B s) ↔ _
    by_cases h : c.val=0 <;> simp [decode,h]
  | cons b bs ih =>
    change bin e d B (jump e d (some (s,c)) b) bs ↔ _
    cases b with
    | true =>
      by_cases h : c.val+1<t
      · rw [jump,dif_pos h,decode,dif_pos h]; exact ih _ _
      · rw [jump,dif_neg h,decode,dif_neg h]
        simp [sink]
    | false =>
      rw [jump,ih,decode]
      cases h : decode e 0 bs with
      | none => simp
      | some v => simp

theorem read_ones (e : A ≃ Fin t) (c : Fin t) (n : ℕ)
    (h : c.val+n < t) (bs : Bits) :
    decode e c (List.replicate n true ++ bs) = decode e ⟨_,h⟩ bs := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have k : c.val+1<t := by omega
    have u : (⟨_,k⟩ : Fin t).val + n < t := by simp; omega
    rw [List.replicate_succ,List.cons_append,decode,dif_pos k,ih _ u]
    congr 1
    apply Fin.ext
    simp
    omega

theorem inverse (e : A ≃ Fin t) (w : List A) : decode e 0 (code e w) = some w := by
  induction w with
  | nil => simp [decode,code]
  | cons a w ih =>
    have h : (0 : Fin t).val + (e a).val < t := by simp
    change decode e 0 ((List.replicate _ true ++ [false]) ++ code e w) = _
    rw [List.append_assoc,read_ones e _ _ h]
    have k : (⟨_,h⟩ : Fin t) = e a := Fin.ext (by simp)
    rw [k,List.cons_append,List.nil_append,decode,ih]
    simp

theorem recover (e : A ≃ Fin t) (c : Fin t) (bs : Bits) (w : List A)
    (h : decode e c bs = some w) :
    List.replicate c.val true ++ bs = code e w := by
  induction bs generalizing c w with
  | nil =>
    by_cases k : c.val=0
    · simp [decode,k] at h
      rw [h,k]
      rfl
    · simp [decode,k] at h
  | cons b bs ih =>
    cases b with
    | true =>
      rw [decode] at h
      split at h
      · rename_i k
        have t0 := ih _ _ h
        change List.replicate (c.val+1) true ++ _ = _ at t0
        rwa [List.replicate_succ',List.append_assoc,List.singleton_append] at t0
      · contradiction
    | false =>
      rw [decode] at h
      cases k : decode e 0 bs with
      | none => simp [k] at h
      | some v =>
        simp [k] at h
        have t0 : bs = code e v := ih _ _ k
        rw [←h,t0]
        simp [code]

theorem compile (e : A ≃ Fin t) (d : S → A → S) (B : S → Prop)
    (s : S) (w : List A) :
    bin e d B (some (s,0)) (code e w) ↔ B (w.foldl d s) := by
  rw [exact_simulation,inverse]
  simp

omit [NeZero t] in
theorem code_len (e : A ≃ Fin t) (w : List A) : w.length ≤ (code e w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    change _ ≤ ((List.replicate (e a).val true ++ [false]) ++ code e w).length
    simp only [List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    omega

omit [NeZero t] in
theorem bin_count (S : Type) (t : ℕ) [Fintype S] :
    Fintype.card (Buffer S t) = Fintype.card S * t + 1 := by
  simp [Buffer]

end Binary
end Addressed

/-! ### Synthesis -/

namespace ClockTree.BasisCase

def treeLike (X : Marked) := unary X ∧
  ∃ t, ∀ Y, Maps X Y ↔ sat t Y

theorem tree_exact (k : Single) : Capacity k treeLike unary :=
  graph_capacity
    (fun a => ⟨⟨(full k a).fin,(full k a).pt,rfl,fun _ h => h⟩,_,treeQuery_maps k a⟩)
    (fun _ => ⟨demo_finite _ _,none,rfl,fun _ h => h⟩)
end ClockTree.BasisCase

namespace Packet
open Addressed.Binary
variable {q k : ℕ} [NeZero q]

abbrev Index (q k : ℕ) := ZMod q ⊕ Fin k

def spaceOf (q k : ℕ) [NeZero q] : Index q k → Type
  | .inl _ => Gate (shape q)
  | .inr _ => Cell q

def initial (q k : ℕ) [NeZero q] : (i : Index q k) → spaceOf q k i
  | .inl _ => gate0 (shape q)
  | .inr _ => .data none 0

noncomputable def trans (h : k≤q^q) : (i : Index q k) → spaceOf q k i → Cmd → spaceOf q k i
  | .inl j => shift j
  | .inr i => step (loc h i) (last i)

def finalTestOf (q k : ℕ) [NeZero q] : (i : Index q k) → spaceOf q k i → Prop
  | .inl _ => gateWin
  | .inr _ => win

def letters (h : k≤q^q) (w : Tokens) :=
  ∀ i, finalTestOf q k i (w.foldl (trans h i) (initial q k i))

theorem exact_language (h : k≤q^q) (w : Tokens) : letters h w ↔ language h w :=
  ⟨fun g => ⟨fun j => g (.inl j),fun i => g (.inr i)⟩,
   fun g i => by cases i with
     | inl j => exact g.1 j
     | inr j => exact g.2 j⟩

def binary (h : k≤q^q) (bs : Bits) :=
  ∀ i, bin cmd (trans h i) (finalTestOf q k i) (some (initial q k i,0)) bs

theorem translated (h : k≤q^q) (w : Tokens) : binary h (Addressed.Binary.code cmd w) ↔ language h w := by
  rw [←exact_language]
  exact forall_congr' (fun _ => compile ..)

theorem exactly (h : k≤q^q) (ne : 0<k) :
    ∃ bs : Bits, q^k ≤ bs.length+1 ∧ ∀ ds, binary h ds ↔ ds=bs := by
  obtain ⟨w,sz,hw⟩ := only_word h ne
  refine ⟨Addressed.Binary.code cmd w,sz.trans (Nat.succ_le_succ (code_len cmd w)),?_⟩
  intro ds
  constructor
  · intro a
    obtain ⟨u,hu,_⟩ := (exact_simulation ..).mp (a (Sum.inl 0))
    have e : ds = Addressed.Binary.code cmd u := recover cmd 0 ds u hu
    rw [e,translated,hw] at a
    rw [e,a]
  · rintro rfl
    exact (translated _ _).mpr ((hw _).mpr rfl)

def ordCode : Ordering ≃ Fin 3 where
  toFun
    | .lt => 0
    | .eq => 1
    | .gt => 2
  invFun
    | 0 => .lt
    | 1 => .eq
    | 2 => .gt
  left_inv c := by cases c <;> rfl
  right_inv := by decide

def cellIso (q : ℕ) :
    Cell q ≃ ((Option Ordering × ZMod q) ⊕ ZMod q ⊕ Option Ordering) where
  toFun
    | .data a x => .inl (a,x)
    | .temp x => .inr (.inl x)
    | .latch a => .inr (.inr (some a))
    | .dead => .inr (.inr none)
  invFun
    | .inl (a,x) => .data a x
    | .inr (.inl x) => .temp x
    | .inr (.inr (some a)) => .latch a
    | .inr (.inr none) => .dead
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨a,y⟩|z|a
    · rfl
    · rfl
    · cases a <;> rfl

theorem cellSize (q : ℕ) [NeZero q] : Nat.card (Cell q) = 5*q+4 := by
  let : Fintype Ordering := Fintype.ofEquiv _ ordCode.symm
  rw [Nat.card_congr (cellIso q),Nat.card_eq_fintype_card]
  have e : Fintype.card Ordering = 3 := by rw [Fintype.card_congr ordCode,Fintype.card_fin]
  simp [ZMod.card,e]
  ring

theorem finiteCells (q : ℕ) [NeZero q] : Finite (Cell q) := by
  let : Fintype Ordering := Fintype.ofEquiv _ ordCode.symm
  exact Finite.of_injective _ (cellIso q).injective

theorem finiteStates (i : Index q k) : Finite (spaceOf q k i) := by
  cases i
  · exact gate_finite _
  · exact finiteCells q

theorem buf_count (S : Type) [Finite S] : Nat.card (Buffer S 9) = 9*Nat.card S + 1 := by
  let := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,bin_count,Nat.mul_comm]

def sizeBound (q k : ℕ) :=
  q*(9*((q*(q*(2*q+2)+3)+1)*2^q)+1)+k*(9*(5*q+4)+1)

theorem size_bound (q k : ℕ) [NeZero q] :
    (∑ i : Index q k, Nat.card (Buffer (spaceOf q k i) 9)) ≤ sizeBound q k := by
  let := gate_finite (shape q)
  let := finiteCells q
  have e : Nat.card (Gate (shape q)) ≤ (q*(q*(2*q+2)+3)+1)*2^q :=
    (gate_bound _).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (shape_len q)))
  rw [Fintype.sum_sum_type]
  simp only [spaceOf,buf_count,cellSize,Finset.sum_const,Finset.card_univ,ZMod.card,
    Fintype.card_fin,smul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left q (Nat.succ_le_succ (Nat.mul_le_mul_left 9 e))) _

open ClockTree.BasisCase

noncomputable def instanceOf (h : k≤q^q) (w : Bits)
    (sole : ∀ ds, binary h ds ↔ ds=w) : Single where
  I := Index q k
  first := .inl 0
  Q i := Buffer (spaceOf q k i) 9
  start i := some (initial q k i,0)
  delta i := jump cmd (trans h i)
  win i := finalTest (finalTestOf q k i)
  word := w
  sole := sole

theorem construction (h : k≤q^q) (ne : 0<k) :
    ∃ w : Bits, q^k ≤ w.length+1 ∧ ∃ sole : ∀ ds, binary h ds ↔ ds=w,
      let b := instanceOf h w sole
      (∑ i : Index q k, Nat.card (b.Q i)) ≤ sizeBound q k ∧
      (∀ i, Finite (b.Q i)) ∧
      2^(2^(q^k-1)) ≤ amount b ∧
      Capacity b boolean boolean ∧ Capacity b unary unary ∧ Capacity b treeLike unary ∧
      ∀ Q D, (∀ a, Q (treeQuery b a)) → (∀ a, D (sample b a)) → Capacity b Q D := by
  obtain ⟨w,len,u⟩ := exactly h ne
  refine ⟨w,len,u,size_bound q k,?_,?_,boolean_exact _,unary_exact _,tree_exact _,
          fun _ _ => graph_capacity⟩
  · intro i
    change Finite (Buffer (spaceOf q k i) 9)
    have := finiteStates i
    infer_instance
  · exact Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (show q^k-1 ≤ w.length by omega))
end Packet

#print axioms ClockTree.Sim.holds
#print axioms ClockTree.Hom.holds
#print axioms ClockTree.holds_pair
#print axioms ClockTree.holds_pack
#print axioms ClockTree.Frontier.depth_cut
#print axioms ClockTree.Frontier.holds_cut
#print axioms ClockTree.Frontier.cut_again
#print axioms ClockTree.Frontier.wildcard
#print axioms ClockTree.Frontier.lift_cut
#print axioms ClockTree.Frontier.lower_cut
#print axioms ClockTree.Frontier.truncate
#print axioms ClockTree.Frontier.compact
#print axioms ClockTree.Frontier.assembled
#print axioms ClockTree.Frontier.recurrence
#print axioms ClockTree.Frontier.more
#print axioms ClockTree.Frontier.zero
#print axioms ClockTree.Frontier.sim_full
#print axioms ClockTree.Frontier.seen_iff
#print axioms ClockTree.Frontier.asc
#print axioms ClockTree.Frontier.stable
#print axioms ClockTree.Frontier.grow
#print axioms ClockTree.Frontier.size
#print axioms ClockTree.Frontier.fixed
#print axioms ClockTree.Frontier.saturate
#print axioms ClockTree.Frontier.safe
#print axioms ClockTree.Frontier.necessary
#print axioms ClockTree.Frontier.finite_forces_test
#print axioms ClockTree.Frontier.choices_size
#print axioms ClockTree.Frontier.unit_choice
#print axioms ClockTree.Frontier.mark_choice
#print axioms ClockTree.Frontier.out_choice
#print axioms ClockTree.Frontier.inn_choice
#print axioms ClockTree.Frontier.meet_iff
#print axioms ClockTree.Frontier.merge_iff
#print axioms ClockTree.Frontier.shell_size
#print axioms ClockTree.Frontier.choose_failed
#print axioms ClockTree.Frontier.summarize
#print axioms ClockTree.Frontier.catalogue_size
#print axioms ClockTree.Frontier.reduce
#print axioms ClockTree.Frontier.build
#print axioms ClockTree.Frontier.criterion
#print axioms ClockTree.Frontier.sharp_depth
#print axioms Addressed.Packing.expand
#print axioms Addressed.Packing.cost
#print axioms Addressed.Packing.padded
#print axioms Addressed.Packing.packing
#print axioms Addressed.Packing.radius
#print axioms ClockTree.Frontier.price_power
#print axioms ClockTree.Frontier.tower
#print axioms ClockTree.Frontier.facts
#print axioms ClockTree.Frontier.bits
#print axioms ClockTree.Frontier.diameter
#print axioms ClockTree.BasisCase.seven
#print axioms ClockTree.BasisCase.N_active
#print axioms ClockTree.BasisCase.valid
#print axioms ClockTree.BasisCase.missed
#print axioms ClockTree.BasisCase.not_apex
#print axioms ClockTree.BasisCase.misses
#print axioms ClockTree.BasisCase.present
#print axioms ClockTree.BasisCase.keep_mark
#print axioms ClockTree.BasisCase.keep_edge
#print axioms ClockTree.BasisCase.establishes
#print axioms ClockTree.BasisCase.member_rejects
#print axioms ClockTree.BasisCase.card_names
#print axioms ClockTree.BasisCase.card_palette
#print axioms ClockTree.BasisCase.unpad
#print axioms ClockTree.BasisCase.body_eq
#print axioms ClockTree.BasisCase.addr_finite
#print axioms ClockTree.BasisCase.palette_total
#print axioms ClockTree.BasisCase.demo_finite
#print axioms ClockTree.BasisCase.tagstep
#print axioms ClockTree.BasisCase.body_demo
#print axioms ClockTree.BasisCase.member_demo
#print axioms ClockTree.BasisCase.diagonal
#print axioms ClockTree.BasisCase.graph_step
#print axioms ClockTree.BasisCase.progressed
#print axioms ClockTree.BasisCase.at_end
#print axioms ClockTree.BasisCase.trace_pin
#print axioms ClockTree.BasisCase.graph_hit
#print axioms ClockTree.BasisCase.body_fit
#print axioms ClockTree.BasisCase.all_fit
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
#print axioms Packet.all_columns
#print axioms Packet.key_unique
#print axioms Packet.space
#print axioms Packet.sign_lt
#print axioms Packet.sign_gt
#print axioms Packet.sign_eq
#print axioms Packet.lex
#print axioms Packet.sign_key
#print axioms Packet.row_len
#print axioms Packet.block_len
#print axioms Packet.shape_len
#print axioms Packet.cat
#print axioms Packet.cons
#print axioms Packet.stays
#print axioms Packet.dead_run
#print axioms Packet.position
#print axioms Packet.descent
#print axioms Packet.pulse_eq
#print axioms Packet.row_eq
#print axioms Packet.skip_row
#print axioms Packet.row_read
#print axioms Packet.rest
#print axioms Packet.compare_rows
#print axioms Packet.read_all
#print axioms Packet.sweep
#print axioms Packet.tour
#print axioms Packet.comparison
#print axioms Packet.packet_read
#print axioms Packet.equal_len
#print axioms Packet.rowwise
#print axioms Packet.tail_len
#print axioms Packet.skip
#print axioms Packet.keyT_inj
#print axioms Packet.gate_bound
#print axioms Packet.gate_finite
#print axioms Packet.empty_fails
#print axioms Packet.framed
#print axioms Packet.prepend
#print axioms Packet.unframe
#print axioms Packet.legal_packets
#print axioms Packet.geom
#print axioms Packet.geomFin
#print axioms Packet.max_value
#print axioms Packet.bounded
#print axioms Packet.done
#print axioms Packet.up
#print axioms Packet.advanced
#print axioms Packet.one_step
#print axioms Packet.progress
#print axioms Packet.unique_run
#print axioms Packet.counter
#print axioms Packet.lt_iff
#print axioms Packet.inside
#print axioms Packet.forced
#print axioms Packet.effect
#print axioms Packet.evaluated
#print axioms Packet.packets_long
#print axioms Packet.only_word
#print axioms Addressed.Binary.sink
#print axioms Addressed.Binary.exact_simulation
#print axioms Addressed.Binary.read_ones
#print axioms Addressed.Binary.inverse
#print axioms Addressed.Binary.recover
#print axioms Addressed.Binary.compile
#print axioms Addressed.Binary.code_len
#print axioms Addressed.Binary.bin_count
#print axioms ClockTree.BasisCase.tree_exact
#print axioms Packet.exact_language
#print axioms Packet.translated
#print axioms Packet.exactly
#print axioms Packet.cellSize
#print axioms Packet.finiteCells
#print axioms Packet.finiteStates
#print axioms Packet.buf_count
#print axioms Packet.size_bound
#print axioms Packet.construction
