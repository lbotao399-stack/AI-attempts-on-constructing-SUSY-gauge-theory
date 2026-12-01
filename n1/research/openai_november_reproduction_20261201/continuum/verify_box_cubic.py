from itertools import product
from sympy import I, simplify
checks=0
z=[1,I,-1,-I]
for R in (1,2,4):
    B=list(product(range(0,4,R),repeat=3))
    off=list(product(range(R),repeat=3))
    v=R**3
    p=[k for k in product(range(4),repeat=3)]
    amp=lambda b,k:sum(z[sum(k[i]*(b[i]+x[i]) for i in range(3))%4] for x in off)
    for b in B:
        for k in p:
            a=amp(b,k)
            assert simplify(a*a.conjugate())<=v*v
            checks+=1
    for k in ((0,0,0),(1,1,0),(2,0,0),(3,2,1)):
        for l in ((0,0,0),(1,0,1)):
            for m in ((0,0,0),(2,3,0)):
                aa=[amp(b,k)*amp(b,l)*amp(b,m) for b in B]
                assert sum(simplify(x*x.conjugate()) for x in aa)<=len(B)*v**6
                if k==l==m==(0,0,0):
                    assert sum(aa)==len(B)*v**3
                checks+=1
print(f"PASS: {checks} exact box-profile and cubic Fourier checks")
