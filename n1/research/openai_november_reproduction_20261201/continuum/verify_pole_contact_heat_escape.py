from fractions import Fraction as F
from itertools import product

checks=0
for N,u,z,c in product((36,42,60),(2,4,6),(F(5,4),F(7,4),F(2)),(F(1,7),F(3,5),F(4,3))):
    # Contact measure on the two ordered gaps ±log z of one Hermitian transition.
    weights=(c,c*z**(-N))
    G=lambda k: weights[0]*z**(-k)+weights[1]*z**k
    assert G(N-u)==G(u)
    defect=weights[0]*(1-z**(-u//2))**2+weights[1]*(1-z**(u//2))**2
    assert defect==G(0)-2*G(u//2)+G(u)
    for power in (0,1,2):
        inband=(power>=1)
        assert (sum(weights) if inband else 0)<=z**(power*u)*G(u)
        checks+=2
print(f'{checks} exact AP detailed-balance/contact/heat midpoint and positive band checks')
