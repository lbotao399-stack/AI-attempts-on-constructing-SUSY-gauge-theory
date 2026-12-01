#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product

def mul(x, y):
    z = {}
    for a, u in x.items():
        for b, v in y.items():
            s = sum((b & ((1<<i)-1)).bit_count()
                    for i in range(a.bit_length()) if a>>i & 1)
            z[a^b] = z.get(a^b,0)+(-1)**s*u*v
    return {k:v for k,v in z.items() if v}

def sm(*args):
    z = {}
    for a in args:
        for k,v in a.items():
            z[k] = z.get(k,0)+v
    return {k:v for k,v in z.items() if v}

def scale(x, a):
    return {k:v*a for k,v in x.items() if a and v}

def inv(A):
    n = len(A)
    a = [list(map(Q,row))+[Q(i==j) for j in range(n)]
         for i,row in enumerate(A)]
    for i in range(n):
        j = next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i]
        a[i] = [v/a[i][i] for v in a[i]]
        for j in range(n):
            if j!=i:
                a[j] = [v-a[j][i]*u for v,u in zip(a[j],a[i])]
    return [r[n:] for r in a]

tests = 0
for f in ([Q(3,5), Q(-4,5), 0],
          [Q(1,3), Q(2,3), Q(-2,3)],
          [Q(1,2)]*4,
          [Q(1,3), Q(2,3), Q(-2,3), 0]):
    n = len(f)
    p = [v*v for v in f]
    assert sum(p)==1
    g = [[{1<<(3*x+a):1} for a in range(3)] for x in range(n)]
    G = [sm(*(scale(g[x][a],f[x]) for x in range(n))) for a in range(3)]
    qt = []
    for a,b,j in ((0,1,2),(1,2,0),(2,0,1)):
        row = []
        for x in range(n):
            ta,tb = (sm(g[x][k],scale(G[k],-f[x])) for k in (a,b))
            row.append(scale(mul(sm(mul(ta,G[a]),mul(tb,G[b])),G[j]),f[x]))
        qt.append(row)  # phase i stripped: inner product = -scalar part
        assert sm(*row)=={}
        for x,y in product(range(n),repeat=2):
            assert -mul(row[x],row[y]).get(0,0) == 2*((x==y)*p[x]-p[x]*p[y])
            tests += 1
    edges = [(x,(x+1)%n) for x in range(n)]
    for es in (edges[:-1],edges):
        d = [[(x==a)-(x==b) for x in range(n)] for a,b in es]
        L = [[sum(e[x]*e[y] for e in d) for y in range(n)] for x in range(n)]
        J = Q(1,n)
        Linv = [[v-J for v in row] for row in
                inv([[v+J for v in row] for row in L])]
        actual = 0
        all_B = []
        for row in qt:
            v = [sm(*(scale(row[y],Linv[x][y]) for y in range(n))) for x in range(n)]
            B = [sm(*(scale(v[x],e[x]) for x in range(n))) for e in d]
            all_B.append(B)
            for x in range(n):
                assert row[x]==sm(*(scale(w,e[x]) for e,w in zip(d,B)))
                tests += 1
            actual -= sum(mul(w,w).get(0,0) for w in B)
            if es==edges:
                assert sm(*B)=={}   # orthogonal to the cycle flow
                tests += 1
        # Edge square-sum spectrum is {4v,12v}; Clifford phase i stripped.
        sigmas=[]
        for ei,e in enumerate(d):
            z=[sum(e[x]*Linv[x][y] for x in range(n)) for y in range(n)]
            var=sum(p[y]*z[y]**2 for y in range(n))-sum(p[y]*z[y] for y in range(n))**2
            sigmas.append(var)
            S=sm(*(scale(mul(B[ei],B[ei]),-1) for B in all_B))
            assert sm(mul(S,S),scale(S,-16*var),{0:48*var**2} if var else {})=={}
            assert S.get(0,0)==6*var
            tests += 2
        target=6*(sum(p[x]*Linv[x][x] for x in range(n))
                  -sum(p[x]*p[y]*Linv[x][y] for x,y in product(range(n),repeat=2)))
        assert actual==target==6*sum(sigmas)
        tests += 1
print(f"PASS: {tests} exact Clifford Gram and discrete Coulomb projection checks")
