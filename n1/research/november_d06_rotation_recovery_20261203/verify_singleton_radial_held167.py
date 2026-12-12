#!/usr/bin/env python3
"""Exact paired macro and radial common-part fixtures."""
from fractions import Fraction as Q
from itertools import product

hs = tuple(product(range(2), repeat=2))
for d in range(1,9):
    retain = Q(d,10)
    for xi in range(1,7):
        contrast = Q(xi,11)
        S = []
        for h,u in hs:
            for k,v in hs:
                old = (1+contrast*(-1)**(h+k+u+v))/16
                for un in range(2):
                    s = retain*(un==u)+(1-retain)/2
                    for vn in range(2):
                        # Coupled Bernoulli variables with unchanged marginals
                        high=min(s,Q(1,2))
                        co={(1,1):high,(1,0):s-high,
                            (0,1):Q(1,2)-high,(0,0):Q(1,2)-s+high}
                        S.append((h,u,k,v,un,vn,old*co[un,vn]))
        for aa,bb in product(range(1,4),repeat=2):
            U=lambda h,u: aa*h+bb*u+h*u
            G=lambda k,v: k+v+k*v
            Pu=lambda h:Q(U(h,0)+U(h,1),2)
            Qg=lambda k:Q(G(k,0)+G(k,1),2)
            full=sum(w*U(h,un)*G(k,vn) for h,u,k,v,un,vn,w in S)
            kept=sum(w*Pu(h)*Qg(k) for h,u,k,v,un,vn,w in S)
            inc=sum(w*(U(h,un)-Pu(h))*G(k,vn) for h,u,k,v,un,vn,w in S)
            e=sum(w*(U(h,un)-Pu(h))**2 for h,u,k,v,un,vn,w in S)
            ee=sum((U(h,u)-Pu(h))**2 for h,u in hs)/4
            g2=sum(w*G(k,vn)**2 for h,u,k,v,un,vn,w in S)
            assert full==kept+inc and e==ee and inc**2<=e*g2
for i,j in product(range(1,15),repeat=2):
    p=[Q(i,20),1-Q(i,20)]; q=[Q(j,20),1-Q(j,20)]
    c=[min(v,w) for v,w in zip(p,q)]
    rr=sum(p)-sum(c)
    if not rr: continue
    measure={(a,b):c[a]*(a==b)+(p[a]-c[a])*(q[b]-c[b])/rr
             for a,b in product(range(2),repeat=2)}
    assert [sum(measure[a,b] for b in range(2)) for a in range(2)]==p
    assert [sum(measure[b,a] for b in range(2)) for a in range(2)]==q
    vals=(Q(3,2),Q(7,2))
    mse=sum(w*(vals[a]-vals[b])**2 for (a,b),w in measure.items())
    assert mse<=2*sum(v*v*abs(a-b) for v,a,b in zip(vals,p,q))
print("R167 exact: 432 paired held/noise tests and 182 unequal radial common-part fixtures PASS")
