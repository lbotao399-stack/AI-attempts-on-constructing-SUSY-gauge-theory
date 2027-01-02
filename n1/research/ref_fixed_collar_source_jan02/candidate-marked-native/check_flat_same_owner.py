"""Independent exact checks: full source-pair aggregate and mixed tray isolation."""
from itertools import product
from fractions import Fraction
from random import Random
rng=Random(20270102)
checks=0
for _ in range(100):
    n=6
    raw={(r,s,y,z,i,j):rng.randrange(-9,10)
         for r,s,y,z,i,j in product(range(2),range(2),range(2),range(2),range(n),range(n))}
    support=[{0,1},{0,2}]
    for owner in ({0,1},{0,2},{0,1,2}):
        K=[[0]*n for _ in range(n)]
        for r,s,y,z,i,j in raw:
            if support[y]|support[z]==owner:
                K[i][j]+=raw[r,s,y,z,i,j]-raw[s,r,z,y,j,i]
        for i,j in product(range(n),repeat=2):
            assert K[i][j]==-K[j][i]
        poly={}
        def put(i,j,c):
            if i!=j:
                p=(min(i,j),max(i,j))
                poly[p]=poly.get(p,0)+(c if i<j else -c)
        for i,j in product(range(n),repeat=2):
            put(i,j,Fraction(K[i][j],2))
            put(n+i,n+j,rng.randrange(-100,100))
            put(i,n+j,rng.randrange(-100,100))
        for i,j in product(range(n),repeat=2):
            val=0 if i==j else poly.get((min(i,j),max(i,j)),0)*(1 if i<j else -1)
            assert val==K[i][j]
            checks+=1
print('PASS',checks,'exact ordered raw slot checks')
