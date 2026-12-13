"""Finite truth-table closure versus the direct profile recurrence.

Masks encode subsets. The closure computes ALL tree-term denotations, not
a depth-limited set of sample trees. For a fixed truncation n a denotation
records full truth in P, full truth in D, and truth of its n-cut in D.
"""
from itertools import product
from random import Random

def members(bits):
    while bits:
        i = bits & -bits
        yield i.bit_length()-1
        bits -= i

class Frame:
    def __init__(self,n,labels,edges):
        self.n, self.all, self.L = n,(1<<n)-1,labels
        self.points = range(n)
        self.modal, self.roles = [],[]
        for e in edges:
            for inv in (0,1):
                nxt = [sum(1<<j for j in range(n) if
                           (e>>((j*n+i) if inv else (i*n+j)))&1) for i in self.points]
                self.roles.append([tuple(members(x)) for x in nxt])
                self.modal.append([sum(1<<x for x in self.points if m&nxt[x])
                                   for m in range(1<<n)])

def terms(P,D,previous=None):
    atoms = [(P.all,D.all,D.all)]+[(a,b,b) for a,b in zip(P.L,D.L)]
    if previous is not None:
        atoms += [(p[x],d[y],d[z]) for x,y,z in previous
                  for p,d in zip(P.modal,D.modal)]
    values,stack = set(),list(atoms)
    while stack:
        triple = x,y,z = stack.pop()
        if triple in values: continue
        if previous is None:
            stack.extend((p[x],d[y],D.all) for p,d in zip(P.modal,D.modal))
        todo = [(x&a,y&b,z&c) for a,b,c in values if (x&a,y&b,z&c) not in values]
        stack.extend(todo)
        values.add(triple)
    return values

def simulation(P,D):
    pairs = set(product(P.points,D.points))
    while True:
        advanced = {(p,b) for p,b in pairs
            if all(not (u>>p & 1) or (v>>b & 1) for u,v in zip(P.L,D.L)) and
            all(any((q,c) in pairs for c in Y[b])
                for X,Y in zip(P.roles,D.roles) for q in X[p])}
        if pairs==advanced: return pairs
        pairs=advanced

def recurrence(P,D,sim,profile):
    def match(p,a,b):
        if any((u>>p & 1) and (v>>a & 1) and not (v>>b & 1)
               for u,v in zip(P.L,D.L)): return False
        for X,Y in zip(P.roles,D.roles):
            for q in X[p]:
                if profile is None:
                    if not any((q,c) in sim for c in Y[b]): return False
                else:
                    for r in Y[a]:
                        if not any((q,r,c) in profile for c in Y[b]): return False
        return True
    return {t for t in product(P.points,D.points,D.points) if match(*t)}

def catalogue(P,D):
    # For every depth, compute all bounded terms by fixed-point closure and
    # separately build the catalogue by exactly |D| binary intersections
    # with a one-level choice, with top available for padding.
    full,small=set(),set()
    def layer(previous):
        return {(P.all,D.all),*zip(P.L,D.L)} | {(p[x],d[y])
            for x,y in previous for p,d in zip(P.modal,D.modal)}
    def merge(a,b):
        return {(p&u,d&v) for p,d in a for u,v in b}
    checked = weakened = 0
    for _ in range(P.n*D.n**2+1):
        f = layer(full)
        while True:
            other=merge(f,f)
            if other==f: break
            f=other
        one=layer(small)
        s={(P.all,D.all)}
        for _ in D.points: s=merge(s,one)
        assert s <= f
        for p,d in f-s:
            assert any(p&u==p and v==d for u,v in s)
        checked += len(f)
        weakened += len(f-s)
        if (full,small)==(f,s): break
        full,small=f,s
    return checked,weakened

def check(P,D):
    sim = simulation(P,D)
    truth=profile=None
    prev=set()
    count,exits = 0,0
    settled=None
    limit=P.n*D.n**2
    for n in range(limit+2):
        truth=terms(P,D,truth)
        profile=recurrence(P,D,sim,profile)
        assert prev <= profile
        if n and prev==profile and settled is None: settled=n-1
        if settled is not None: assert profile==prev
        if not n:
            assert sim=={(p,b) for p,b in product(P.points,D.points)
                         if all(not (x>>p&1) or y>>b&1 for x,y,_ in truth)}
        brute={(p,a,b) for p,a,b in product(P.points,D.points,D.points)
               if all(not (x>>p&1 and z>>a&1) or y>>b&1 for x,y,z in truth)}
        assert profile==brute
        # A set of distinguished targets may select several different points.
        for p,R in product(P.points,range(1,D.all+1)):
            direct=all(not (x>>p&1 and not y&R) or not z&R for x,y,z in truth)
            test=all(any((p,a,b) in profile for b in members(R)) for a in members(R))
            assert direct==test
            count+=1
            exits+=int(not test)
        prev=profile
    assert settled is not None and settled<=limit
    return count,exits,settled

def main():
    frames=[Frame(n,[l],[e]) for n in (1,2)
            for l in range(1<<n) for e in range(1<<(n*n))]
    random=Random(784309)
    def draw():
        n=random.choice([2,3])
        return Frame(n,[random.randrange(1<<n) for _ in range(4)],
                     [random.randrange(1<<(n*n)) for _ in range(2)])
    for key,cases in [('exhaustive',list(product(frames,repeat=2))),
                      ('two roles, four labels',[(draw(),draw()) for _ in range(180)])]:
        count=exits=maxd=cat=weaker=0
        for P,D in cases:
            c,e,d=check(P,D)
            size,reduced=catalogue(P,D)
            cat+=size; weaker+=reduced
            count+=c; exits+=e; maxd=max(maxd,d)
        assert exits>0 and maxd>0
        print(f'{key}: pairs={len(cases)} root-tests={count} negative-tests={exits} '
              f'largest-first-fixed-index={maxd} catalogue-tests={cat} weakened={weaker}')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    main()
