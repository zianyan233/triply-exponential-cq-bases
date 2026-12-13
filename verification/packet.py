"""Independent complete transition tables; no solver or floating point.

BFS works over actual bits. Absorbing failures can be discarded immediately.
For accepted instances the reverse-live reachable subgraph must be one path;
all its labels are checked against the base-q reference expansion.
"""
from collections import deque, defaultdict
from itertools import product
from dataclasses import dataclass

PROBE, NEXT, LOOKUP, PREV, IDLE, CHECK, CLOSE, TURN, COMMIT = range(9)
SIGMA = range(9)
LO, EQ, HI = 1, 2, 3

@dataclass(frozen=True)
class DFA:
    table: tuple
    start: int
    accept: frozenset
    sinks: frozenset

    def __post_init__(self):
        n = len(self.table)
        assert 0 <= self.start < n and self.accept.isdisjoint(self.sinks)
        assert all(0 <= t < n for row in self.table for t in row)
        assert all(0 <= s < n for s in self.accept | self.sinks)
        assert all(set(self.table[s]) <= self.sinks for s in self.sinks)

def macro(n,start,step,accept,bad):
    return DFA(tuple(tuple(step(z,c) for c in SIGMA) for z in range(n)),
               start, frozenset(filter(accept,range(n))), frozenset(filter(bad,range(n))))

def binary(a):
    fail = 9*len(a.table)
    table = tuple((9*a.table[s][c],9*s+c+1 if c<8 else fail)
                  for s in range(len(a.table)) for c in SIGMA) + ((fail,fail),)
    return DFA(table,9*a.start,frozenset(9*s for s in a.accept),
               frozenset({fail}|{9*s+c for s in a.sinks for c in SIGMA}))

def register(q,f,top):
    T = 4*q
    latch = 5*q
    dead = 5*q+3
    def step(s,c):
        if s<T:
            b,z = divmod(s,q)
            if c==PROBE and s==0: return T
            if c==TURN: return b*q+(z+1)%q
            if c==COMMIT and b:
                if b==LO: return 0 if not top and z+1==q else dead
                if b==EQ: return z+1 if z+1<q else dead
                return z
        elif s<latch:
            z = s-T
            if c==NEXT: return T+(z+1)%q
            if c==LOOKUP: return T+f[z]
            if c==PREV: return latch if not z else T+z-1
            if c==CHECK: return latch+2 if z else T
            if c==CLOSE: return EQ*q
        elif s<dead and c==CLOSE:
            return (s-latch+1)*q
        return s
    return macro(dead+1,0,step,lambda s:s==q-1,lambda s:s==dead)

def template(q):
    row = [PROBE]
    for j in range(q):
        row += [NEXT]*j + [LOOKUP] + [(j,k) for k in range(q)] + [CHECK]
    result = (row+[CLOSE,TURN])*q
    assert len(result) <= q*(q*(2*q+2)+3)
    return result

def parser(q,j):
    T = template(q)
    mask = 2**q-1
    def step(s,c):
        k,m = divmod(s,mask+1)
        if k==len(T): return mask if c==COMMIT and m else 0
        a = T[k]
        if type(a)==int:
            if c!=a: m=0
        elif a[0]==j:
            m &= sum(1<<x for x in range(q) if c==(PREV if a[1]<x else IDLE))
        return (k+1)*(mask+1)+m
    return macro((len(T)+1)*(mask+1),mask,step,lambda s:0<s<=mask,lambda s:s%(mask+1)==0)

def packet(q,g):
    row = [PROBE]
    for j,x in enumerate(g):
        row += [NEXT]*j+[LOOKUP]+[PREV]*x+[IDLE]*(q-x)+[CHECK]
    return (row+[CLOSE,TURN])*q+[COMMIT]

def check_cells(q):
    universe = list(product(range(q),repeat=q))
    cases = 0
    for f in universe:
        for top in (False,True):
            d = register(q,f,top)
            for g in universe:
                w = packet(q,g)
                for z in range(q):
                    s = z
                    for a in w: s=d.table[s][a]
                    if f<g: expected = 0 if z==q-1 and not top else 5*q+3
                    elif f==g: expected = z+1 if z+1<q else 5*q+3
                    else: expected = z
                    assert s==expected,(q,f,g,z,s)
                    cases+=1
    print('all register transitions',q,cases)

def reference(q,k,addresses):
    out = []
    for t in range(q**k-1):
        i = next(j for j in range(k) if (t//q**j)%q<q-1)
        for c in packet(q,addresses[i]): out += [1]*c+[0]
    return out

def check_bank(q,k):
    addresses = list(product(range(q),repeat=q))
    assert 1<=k<=len(addresses)
    bank = [register(q,addresses[i],i==k-1) for i in range(k)] + [parser(q,j) for j in range(q)]
    machines = tuple(map(binary,bank))
    source = tuple(a.start for a in machines)
    graph,parents = {},defaultdict(list)
    seen,work = {source},deque([source])
    finals = set()
    while work:
        s = work.popleft()
        if all(x in a.accept for x,a in zip(s,machines)): finals.add(s)
        graph[s] = []
        for b in range(2):
            z = tuple(a.table[x][b] for x,a in zip(s,machines))
            if any(x in a.sinks for x,a in zip(z,machines)): continue
            parents[z].append(s)
            graph[s].append((b,z))
            if z not in seen: seen.add(z); work.append(z)
    assert len(finals)==1
    live,work = set(finals),list(finals)
    while work:
        for z in parents[work.pop()]:
            if z not in live: live.add(z); work.append(z)
    assert source in live
    out,visited,s = [],set(),source
    while True:
        assert s not in visited
        visited.add(s)
        children = [(b,z) for b,z in graph[s] if z in live]
        if s in finals:
            assert not children
            break
        (b,s), = children
        out.append(b)
    assert visited==live and out==reference(q,k,addresses) and len(out)+1>=q**k
    facts = sum(4*len(a.table)+3+2*len(a.accept) for a in machines)+88
    bits = sum(m+2 + 3*m + (m+r+1)*(2*m).bit_length()
               for m,r in [(4*len(a.table)+3+2*len(a.accept),2*len(a.table)+1)
                           for a in machines] + [(88,68)])
    print(f'q={q} k={k} factors={len(machines)} reachable={len(seen)} '
          f'sole_bits={len(out)} unary_facts={facts} unary_bits={bits}')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    for q in (2,3,4): check_cells(q)
    for q,k in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3)]: check_bank(q,k)
