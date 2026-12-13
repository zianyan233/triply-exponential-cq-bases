"""Independent audit of seven-element-template basis. No files imported."""
from itertools import product
from collections import Counter
from random import Random
from math import prod
# low two bits: tag 0 and tag 1; high two: colors 0 and 1.
def positive(k,j):
    def p(i,b,c): return 4*i+2*c+b
    W=4*(k+2)
    A=[3 | (12 if a//4==k+1 and a%4>=2 else 0) for a in range(W)]
    E=set()
    for i,b in product(range(k+1),range(2)):
        u=p(i,b,0); v=p(i,b,1)
        if not i:E.add((u,0,v))
        if i and (i!=j+1 or b==0):E.add((u,0,p(i-1,b,0)))
        if i!=j or b==0:E.add((v,1,p(i,1 if i==j else b,0)))
        if i!=j or b==1:E.add((v,0,p(i+1,0 if i==j else b,1)))
    return (A,E,{p(k,0,0)})
def neg():
    A=[3,3,12,13,14,15,15]# miss0,miss1,pass0,pass-tag0,pass-tag1,pass-both,apex
    E={(x,b,y) for x,b,y in product(range(7),range(2),range(6))
        if (x==6 and y<2) or (2<=x<=5) or (x<2 and (y<2 or not(A[y]>>x&1)))}
    return A,E,{6}
def facts(X):return sum(a.bit_count() for a in X[0])+len(X[1])
def maps(X,Y):# exact finite CSP + MRV, no Horn or product reduction
    A,E,P=X;B,F,Q=Y
    W=[{j for j,b in enumerate(B) if not a&~b and (i not in P or j in Q)} for i,a in enumerate(A)]
    if not all(W):return False
    def solve(W):
        while True:
            old=sum(map(len,W))
            for i,b,j in E:
                W[i]={v for v in W[i] if any((v,b,w) in F and (i!=j or v==w) for w in W[j])}
                W[j]={w for w in W[j] if any((v,b,w) in F and (i!=j or v==w) for v in W[i])}
                if not W[i] or not W[j]:return False
            if old==sum(map(len,W)):break
        undec=[i for i,a in enumerate(W) if len(a)>1]
        if not undec:return True
        t=min(undec,key=lambda i:len(W[i]))
        return any(solve(W[:t]+[{v}]+W[t+1:]) for v in W[t])
    return solve(W)
def good(X):
    A,E,P=X
    g={i for i,a in enumerate(A) if a&12}
    while True:
        a=g|{i for i in range(len(A)) if all(any(x==i and y in g and A[y]>>b&1 for x,_,y in E) for b in range(2))}
        if a==g:return any(x in P and y in g for x,_,y in E)
        g=a
def theorem_dual():
    N=neg();assert facts(N)==88
    tests=0
    for a,b,e,p in product(range(16),range(16),range(256),range(4)):
        E={(i,d,j) for i,d,j in product(range(2),repeat=3) if e>>(4*i+2*d+j)&1};P={i for i in range(2) if p>>i&1}
        X=([a,b],E,P)
        assert maps(X,N)==(not any(j in P for _,_,j in E) and not good(X));tests+=1
    print('two-role diagrams arbitrary marks, loops, labels, orientations:',tests)
def dist(k):
    factors=[positive(k,j) for j in range(k+1)]
    assert sum(facts(p) for p in factors)+88==14*k*k+37*k+112
    nstates=prod(len(p[0]) for p in factors)
    # all product facts, including out-of-sync edges
    nodes=set();E=set();F={}
    for b in range(2):
        for w in product(*[[(a,c) for a,q,c in f[1] if b==q] for f in factors]):
            x,y=zip(*w);nodes.update([x,y]);E.add((x,b,y))
            F.setdefault(x,set()).add((b,y,1));F.setdefault(y,set()).add((b,x,0))
    root=(4*k,)*(k+1);u=root;prev=set();word=[]
    while True:
        arcs=F[u]
        assert sum(1-d for b,y,d in arcs)==int(bool(prev))
        assert len(arcs)<=int(bool(prev))+1
        assert u not in prev;prev.add(u)
        z=[(b,y) for b,y,d in arcs if d]
        assert all(factors[j][0][v]==15 for j,v in enumerate(u)) == (not z)
        if not z:break
        b,u=z[0];word.append(b)
    assert len(word)==8*(1<<k)-4 and word[0]==0
    print('full product k/states/raw edges/path length',k,nstates,len(E),len(word))
def palette(name,quot=False):
    # direct incidence presentation, node 0=root, node 1=tree top, indices 8..15=leaves
    labels=[0,0]+[1<<(i&1) for i in range(2,16)]
    for i in range(8):labels[8+i]|=4<<((name>>i)&1)
    edges={(i//2,int(2<=i<=3),i) for i in range(1,16)}
    return labels,edges,{0}
def transport(X,f):
    A,E,P=X;C=[0]*(1+max(f))
    for j,x in enumerate(f):C[x]|=A[j]
    return C,{(f[u],b,f[v]) for u,b,v in E},{f[x] for x in P}
def palettes(X):
    A,E,P=X
    def choose(v,depth):
        if depth==3:return {i for i in range(2) if A[v]>>(2+i)&1}
        picks=[]
        for i in range(2):
            picks.append(set().union(*(choose(w,depth+1) for u,b,w in E if u==v and b==int(depth==0) and A[w]>>i&1)))
        return {p|(q<<(1<<(2-depth))) for p,q in product(*picks)}
    return set().union(*(choose(w,0) for u,b,w in E if u in P and b==0))
def compare():
    D=positive(0,0);N=neg();colors=[palette(i) for i in range(256)]
    for i,X in enumerate(colors):
        assert maps(X,D) and not maps(X,N)
        assert palettes(X)=={i}
    for i,j in product(range(256),repeat=2):
        assert maps(colors[i],colors[j])==(i==j)
    print('direct homomorphisms between canonical databases: 65536')
    rand=Random(2116);counts=Counter()
    for i in range(1200):
        idx=rand.randrange(256);x=colors[idx]
        f=[0,1]
        for d in (2,4,8):
            for j in range(d):f.append(rand.randrange(d,d+j+1))
        A,E,P=transport(x,f)
        # Add a second marked source, then a disconnected irrelevant component.
        m=len(A);A.extend([3,3,3]);P.add(m);E.add((m,0,1));E.add((m+1,0,m+2))
        assert maps((A,E,P),D) and not maps((A,E,P),N)
        found=palettes((A,E,P));assert idx in found
        if len(found)>1:counts['nonunique representative']+=1
        # Flip one random atom; check arbitrary Root multiplicity and orientation.
        if i%3==0:P.clear()
        if i%3==1:P.add(rand.randrange(m+3))
        if i%3==2:E.add((rand.randrange(m),rand.randrange(2),rand.randrange(m+1)))
        X=(A,E,P)
        assert maps(X,N)==(not any(v in P for _,_,v in E) and not good(X))
        if maps(X,D) and not maps(X,N):
            assert palettes(X);counts['fit']+=1
        else:counts['not fit']+=1
    print('1200 quotient cases and variants',counts)
if __name__=='__main__':
    for k in range(4):dist(k)
    theorem_dual();compare()
