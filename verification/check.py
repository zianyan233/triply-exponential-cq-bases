"""Integer-only independent checks for the seven-state basis construction.

The state list for the negative is given literally. Horn derivation, brute-force
homomorphism, tree evaluation, clock product and address tests are distinct.
"""
from itertools import product
from functools import lru_cache

F0, F1, T0, T1 = 1, 2, 4, 8
BOTH = T0 | T1
ENDS = F0 | F1


class Graph:
    def __init__(self, marks, arcs):
        self.marks = list(marks)
        self.arcs = set(arcs)
        self.out = [[0]*len(marks) for _ in range(2)]
        self.inc = [[0]*len(marks) for _ in range(2)]
        for x,d,y in self.arcs:
            self.out[d][x] |= 1<<y
            self.inc[d][y] |= 1<<x
        self.unary = [sum(1<<i for i,v in enumerate(marks) if v & m == m) for m in range(16)]

    @lru_cache(None)
    def back(self,d,targets):
        return sum(1<<j for j,v in enumerate(self.out[d]) if targets & v)

    def facts(self):
        return sum(m.bit_count() for m in self.marks) + len(self.arcs)


def small():
    # apex, four passes, fail-to-have-a-0-child, fail-to-have-a-1-child
    labels = [15,3,7,11,15,12,12]
    rows = [(5,6)] + [(1,2,3,4,5,6)]*4 + [(1,3,5,6),(1,2,5,6)]
    g = Graph(labels, [(x,d,y) for x,row in enumerate(rows) for y in row for d in (0,1)])
    assert g.facts() == 88
    return g


def check_dual(g):
    total = [0]*4
    for n in range(1,4):
        # If there are no marked roots, the all-label pass has self-loops.
        assert g.marks[4]==15 and all((4,d,4) in g.arcs for d in (0,1))
        total[0] += (16**n) * (1 << (n*n))
        # By renaming, put the r marked points first. There is no edge to
        # a mark. The two negative roles coincide, so take the edge union.
        for r in range(1,n+1):
            possible = list(product(range(n),range(r,n)))
            for bits in range(1 << len(possible)):
                edges = [e for i,e in enumerate(possible) if bits >> i & 1]
                succ = [[y for u,y in edges if u==x] for x in range(n)]
                maps = []
                for tail in product(range(7),repeat=n-r):
                    image = (0,)*r+tail
                    if all((image[x],0,image[y]) in g.arcs for x,y in edges):
                        maps.append(tuple(g.marks[a] for a in image))
                # Labels at marks cannot influence successors, nor constrain
                # a map to the fully marked apex. Count all 16**r possibilities.
                for tail in product(range(16),repeat=n-r):
                    labels = (0,)*r+tail
                    hom = any(all(m & v == m for m,v in zip(labels,im)) for im in maps)
                    sat = {x for x,m in enumerate(labels) if m & ENDS}
                    while True:
                        more = {x for x in range(n) if all(
                            any(y in sat and labels[y] & b for y in succ[x]) for b in (T0,T1))}
                        if more <= sat:
                            break
                        sat |= more
                    success = any(y in sat for x in range(r) for y in succ[x])
                    assert hom != success
                    total[r] += 16**r
    print("merged-role structures, n=1..3, fixed mark set of size 0,1,2,3:",total)


def word(k):
    # Compute the recursive expected string independently of the clock BFS.
    v = [0]
    for _ in range(k):
        v = [0]+v+[1]+v+[0]
    return v+[1]+v+[0]


def cell(i,mode,bit):
    return 4*i+2*mode+bit


def component(k,j):
    marks = [BOTH]*(4*(k+2))
    for b in (0,1):
        marks[cell(k+1,1,b)] |= ENDS
    arcs = []
    for i,b in product(range(k+1),(0,1)):
        r,c = cell(i,0,b),cell(i,1,b)
        if i==0:
            arcs.append((r,0,c))
        elif j!=i-1 or b==0:
            arcs.append((r,0,cell(i-1,0,b)))
        for label in (0,1):
            if i==j and b==label:
                continue
            arcs.append((c,label,cell(i+1-label,1-label,label if i==j else b)))
    return Graph(marks,arcs)


def check_path(k):
    factors = [component(k,j) for j in range(k+1)]
    facts = sum(g.facts() for g in factors)
    assert facts == 14*k*k+37*k+24
    initial = cell(k,0,0)
    x=(initial,)*(k+1)
    def neighbors(x,backwards=False):
        for d in (0,1):
            cols = [(g.inc if backwards else g.out)[d][z] for z,g in zip(x,factors)]
            if not all(cols):
                continue
            yield from ((d,y) for y in product(*[
                [i for i in range(m.bit_length()) if m>>i & 1] for m in cols]))
    assert not list(neighbors(x,True))
    found=[]
    while True:
        s = list(neighbors(x))
        if not s:
            break
        assert len(s)==1
        d,y=s[0]
        assert list(neighbors(y,True))==[(d,x)]
        assert not all(g.marks[z]&ENDS for g,z in zip(factors,x))
        found.append(d)
        assert len(found) <= 4*(2**(k+1)-1)
        x=y
    assert x==(cell(k+1,1,0),)*(k+1)
    assert found==word(k) and len(found)==4*(2**(k+1)-1)
    print("k, positive facts, leaf depth after prefix:",k,facts,len(found)-1)
    return factors,initial,found


def query(path,colors):
    # Root 0, first forced step to 1, subsequent binary-heap children 2x,2x+1.
    leaves = 1 << (len(path)-1)
    mark = [0]*(2*leaves)
    sons = [[] for _ in mark]
    sons[0].append((path[0],1))
    for x in range(1,2*leaves):
        if x != 1:
            mark[x] |= (T0,T1)[x&1]
        if x < leaves:
            sons[x] = [(path[x.bit_length()],2*x+b) for b in (0,1)]
        else:
            mark[x] |= (F0,F1)[colors>>(x-leaves)&1]
    return mark,sons


def roots(g,t):
    labels,sons = t
    accept = [0]*len(labels)
    for x in reversed(range(len(labels))):
        row = g.unary[labels[x]]
        for d,y in sons[x]:
            row &= g.back(d,accept[y])
        accept[x] = row
    return accept[0]


def address_test(path,colors):
    # Finite rooted component. Both roles exist to each child; the terminal
    # markers on internal nodes deliberately allow arbitrary early choices.
    leaves = 1 << (len(path)-1)
    m = [0]*(2*leaves)
    e = [(0,d,1) for d in (0,1)]
    for x in range(1,len(m)):
        if x!=1:
            m[x] |= (T0,T1)[x&1]
        if x>=leaves:
            m[x] |= (F0,F1)[colors>>(x-leaves)&1]
        else:
            m[x] |= ENDS
            e.extend((x,d,2*x+b) for d in (0,1) for b in (0,1))
    return Graph(m,e)


def matrix(path,colors):
    # Every entry via direct tree-to-graph evaluation. No calls to the clock.
    trees = [query(path,c) for c in colors]
    pairs=0
    for j,c in enumerate(colors):
        g = address_test(path,c)
        for i,t in enumerate(trees):
            assert bool(roots(g,t)&1)==(i==j)
            pairs+=1
        g.back.cache_clear()
    return pairs


def main():
    g = small()
    check_dual(g)
    for k in range(10):
        fs,x,w=check_path(k)
        if k>1:
            continue
        n=1 << (len(w)-1)
        if k==0:
            colors = list(range(1<<n))
        else:
            colors = [0,(1<<n)-1,1,1<<(n-1)]+[
                sum(((i>>j)&1)<<i for i in range(n)) for j in range(11)]
        assert len(set(colors))==len(colors)
        for c in colors:
            t=query(w,c)
            assert all(roots(h,t) & (1<<x) for h in fs)
            assert not (roots(g,t)&1)
        print("  admitted canonical queries, leaf count, exhaustive palette:",len(colors),n,k==0)
        if k==0:
            print("  exact diagonal matrix entries:",matrix(w,colors))
        else:
            # The dimension is 2^2048 here. Check sample rows by direct
            # descent into the unique children of the two indicated tags.
            pairs=0
            for c in colors:
                model = address_test(w,c)
                for other in colors:
                    labels,sons = query(w,other)
                    ok=True
                    for u,row in enumerate(sons):
                        ok &= labels[u]&model.marks[u]==labels[u]
                        for d,v in row:
                            assert (u,d,v) in model.arcs
                            if u:
                                assert len([b for b in (2*u,2*u+1)
                                    if labels[v]&BOTH==model.marks[b]&BOTH])==1
                    assert ok==(c==other)
                    pairs+=1
            print("  selected direct tagged descents:",pairs)
    print("PASS")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()
