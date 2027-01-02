from fractions import Fraction as Q
from math import comb
from itertools import product
checks=0
for m in range(9):
    for b0,b2,q0,q2 in [(Q(1,7),Q(2,9),Q(1,4),Q(1,5)),(Q(2,3),Q(0),Q(1,11),Q(2,7)),(Q(0),Q(1,3),Q(0),Q(1,2))]:
        a=[Q(0)]*(m+2)
        for bits in product(range(2), repeat=m+1):
            w=[b0,b2][bits[0]]
            for c in bits[1:]: w *= [q0,q2][c]
            a[sum(bits)] += w
        for j, v in enumerate(a):
            x=(b0*comb(m,j)*q0**(m-j)*q2**j if j<=m else 0)
            x+=(b2*comb(m,j-1)*q0**(m-j+1)*q2**(j-1) if 1<=j<=m+1 else 0)
            assert v==x; checks+=1
for b0,b2,q0,q2 in [(Q(1,7),Q(2,9),Q(1,4),Q(1,5)),(Q(2,3),Q(0),Q(1,11),Q(2,7))]:
    g=[b0/(1-q0)]
    for j in range(1,12):
        g.append(b0*q2**j/(1-q0)**(j+1)+b2*q2**(j-1)/(1-q0)**j)
        assert (1-q0)*g[j]-q2*g[j-1]==(b2 if j==1 else 0)
        checks+=1
    assert g[1]-b2 == b2*q0/(1-q0)+b0*q2/(1-q0)**2; checks+=1
for T in range(2,11):
    r=Q(1,2)**(2*T)
    m=r/(1+r)
    den=1+m*(1+r)
    # h'_T(m) from quotient rule: denominator is 1+r at m_T.
    h=(r-m*(1+r))/den
    derivative=-(1+r)**2/den**2
    assert h==0 and derivative==-1; checks+=2
print(f"{checks} exact rational checks PASS")
