from fractions import Fraction as F
from math import log10
V=6**4; E=4*V; R=E-V+1; depth=4*3
assert (V,E,R)==(1296,5184,3889)
assert 2*depth+1==25 and 25//6==4
assert F(25,1000)+4*F(2,1000)<F(17,500)
assert 2001**16<10**53
n=3*R
assert (4*10**(14338+53+2740))*17**n < 500**n
# sphere chart upper <= rho^3 also holds through 17/500.
assert (1-F(17,500)**2)*4>1
print('PASS tree edges/fundamental loops and exact gauge-saturated probability <1e-2740')
print('log10 conservative cap about',log10(4)+14338+53+n*log10(17/500))
