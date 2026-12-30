#!/usr/bin/env python3
from fractions import Fraction as Q
from math import ceil, floor
checks=0
for s in range(3):
    a0=Q(1,32*3**s)
    for delta in [Q(1,8),Q(2),Q(19,2)]:
      J=ceil(2*(8+delta)/a0)
      for p in range(6):
        k=0
        while Q(3**k,2)<max((p+1)*J*a0,4*delta+1): k+=1
        ell=Q(3**k,2)
        assert (ell/a0).denominator==1; checks+=1
        for i in range(k,k+3):
            M=Q(3**i)/ell
            assert M.denominator==1 and M.numerator%2==0; checks+=1
        sets=[[(Q(401*j-901),Q(17*j-102),Q(-2*j),Q(9*j*j)) for j in range(p)],
              [(Q(-117),Q(0),Q(51),Q(3)) for j in range(p)],
              [(a0/2+J*a0*j,ell*j,Q(-j)*ell,a0/2-J*a0*j) for j in range(p)]]
        for centers in sets:
          offsets=[]
          for mu in range(4):
            def sep(c,y):
                z=(c-y)%ell
                return min(z,ell-z)
            allowed=[a0/2+j*J*a0 for j in range(p+1) if all(sep(c[mu],a0/2+j*J*a0)>=8+delta for c in centers)]
            assert allowed; checks+=1
            y=allowed[0]
            assert 0<=y<ell and (y/a0-Q(1,2)).denominator==1; checks+=1
            offsets.append(y)
          cells=[tuple(floor((x-y)/ell) for x,y in zip(c,offsets)) for c in centers]
          assert len(set(cells))<=p; checks+=1
          for c,n in zip(centers,cells):
            for x,y,z in zip(c,offsets,n):
              for endpoint in [x-8,x,x+8]:
                assert y+ell*z+delta<=endpoint<=y+ell*(z+1)-delta; checks+=1
# mutation: only p candidates, exactly p centers lying on them
a0=Q(1,32); p=4; delta=Q(1); J=ceil(2*(8+delta)/a0); ell=(p+1)*J*a0
c=[a0/2+j*J*a0 for j in range(p)]
assert not any(all(min((z-y)%ell,(y-z)%ell)>=8+delta for z in c) for y in c)
# mutation: forget half-link shift
assert (Q(0)/a0-Q(1,2)).denominator!=1
# mutation: fixed origin taken without offset selection
assert min((a0/2-a0/2)%ell,(a0/2-a0/2)%ell)<8+delta
print(f"PASS: {checks} exact rational offset/margin/period checks and 3 detected mutations")
