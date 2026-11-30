"""Exact finite checks; no analytic or physical chart certification."""
from random import Random
from fractions import Fraction as Q
from sympy import Matrix, eye, zeros
from itertools import product
rng = Random(143208)

def mm(a,b,r):
    c = [zeros(2) for _ in range(1<<r)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i&j == 0:
                c[i|j] += x*y
    return c

count=0
for r in range(1,5):
    for _ in range(24):
        n=1<<r
        a=[Matrix([[rng.randint(-3,3) for _ in range(2)] for _ in range(2)]) for _ in range(n)]
        a[0] = Matrix([[4,1],[1,3]])
        g0=a[0].inv()
        g=[g0]+[zeros(2) for _ in range(n-1)]
        for i in range(1,n):
            g[i]=-g0*sum((a[j]*g[i^j] for j in range(1,i+1) if j&i==j),zeros(2))
        ident=[eye(2)]+[zeros(2) for _ in range(n-1)]
        assert mm(a,g,r)==ident and mm(g,a,r)==ident
        d=[zeros(2)]+[g0*x for x in a[1:]]
        z=ident[:]
        p=ident[:]
        for k in range(1,r+1):
            p=mm(p,d,r)
            z=[x+(-1)**k*y for x,y in zip(z,p)]
        assert g==[x*g0 for x in z]
        count += n
scaled=0
for t,k,n in product((Q(0),Q(1,9),Q(1,2),Q(9,10),Q(1)),range(1,6),range(1,9)):
    assert k*t**n<=k*t
    scaled+=1
print(f'PASS {count} exact squarefree noncommuting inverse coefficients and {scaled} normalized jet rate controls')
