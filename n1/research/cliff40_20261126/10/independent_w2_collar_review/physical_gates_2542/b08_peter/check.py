import json
from fractions import Fraction as F
from math import factorial, log10

N=36; Vs=N**3; V=N**4; M=6*V
inv_rho=1200*V
B=2**40*(inv_rho+1)
assert F(11,4)**16 < 2**24
def receipt(L):
    n=L+1
    assert 4*F(n+2,n*(n+1)) < F(1,2)
    b=2**25*n*(n+1)**2*F(4**n,factorial(n+1))
    assert 4*M*b < F(1,2)
    e=32*M*B*b
    dim=(L+1)*(L+2)*(2*L+3)//6
    return e,dict(L=L,spin_max=str(F(L,2)), error_exact=str(e),err_display=float(e),
                  electric_link_dim=dim,full_kinematic_slice_log10=3*Vs*log10(dim)+6*Vs*log10(2))
for l,t in [(61,7),(69,16),(70,17),(72,19)]:
    e,_=receipt(l)
    assert e < F(1,10**t)
print(json.dumps({str(l):receipt(l)[1] for l in (61,69,70,72)}, indent=2))
