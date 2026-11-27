from fractions import Fraction as F
from math import factorial
import json
# One-link Haar E(q_i^2)=1/4, E(q_i^4)=1/8 and E(q_i^2 q_j^2)=1/24.
mplus=2*(F(1,8)+F(1,24))-F(1,4)
mminus=4*F(1,24)-F(1,4)
witness=2*mplus*mplus+2*mminus*mminus
assert mplus==F(1,12) and mminus==-mplus and witness==F(1,36)
# Path-by-path proof uses strict lower (2/9)e^-88 > (2/9)10^-44.
# For |centred R*R|<=4 after integrating exp(40(q0+r0)) <= exp(80),
# the geometric tail is at most 4*exp(-8)*the following rational bound.
T=4*F(8**201,factorial(201))/(1-F(8,202))
assert T<F(1,10**190)
print(json.dumps(dict(unweighted_second_shared_moment=str(witness),
    unweighted_product_marginals='0',
    actual_beta8_normalized_covariance_strict_lower='(2/9)*10^-44',
    order_200_shared_exp_remainder_abs_upper='10^-190',
    scope='two selected native bond factors, identity spectator links, actual conditional Wilson; not full Pf or Ward'),indent=2))
