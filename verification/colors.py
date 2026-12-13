"""Integer-only independent checks for the seven-state basis construction.

The state list for the negative is given literally. Horn derivation, brute-force
homomorphism, tree evaluation, cyclic positives and address tests are distinct.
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
    # Every entry via direct tree-to-graph evaluation. No calls to the positives.
    trees = [query(path,c) for c in colors]
    pairs=0
    for j,c in enumerate(colors):
        g = address_test(path,c)
        for i,t in enumerate(trees):
            assert bool(roots(g,t)&1)==(i==j)
            pairs+=1
        g.back.cache_clear()
    return pairs


def padded_positive(word,d):
    # Complete binary DFA accepting exactly word followed by any number
    # of d's; accepting states have successors and directed cycles.
    n=len(word)
    dead=n+1
    arcs=[(n+2,0,0)]
    for j in range(n+2):
        for b in range(2):
            target=dead
            if j<n and b==word[j]:target=j+1
            if j==n and b==d:target=j
            arcs.append((j,b,target))
    m=[BOTH]*(n+3)
    m[n]|=ENDS
    g=Graph(m,arcs)
    assert g.facts()==4*(n+2)+3+2
    return g

def main():
    g=small()
    check_dual(g)
    for depth in range(4):
        count,pairs=0,0
        for w in product(range(2),repeat=depth):
            path=(0,)+w
            colors=range(1<<(1<<depth))
            positives=[padded_positive(w,d) for d in (0,1)]
            for c in colors:
                t=query(path,c)
                assert not (roots(g,t)&1)
                assert all(roots(h,t) & (1<<(depth+2)) for h in positives)
                count+=1
            pairs+=matrix(path,colors)
        print(f'length={depth} fitting colors={count} comparisons={pairs}')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    main()
