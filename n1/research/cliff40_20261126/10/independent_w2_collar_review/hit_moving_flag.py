"""Exact source/score boundary test on a restored two-tag interval (synthetic)."""
from fractions import Fraction as F

def row(mass,tag):
    return tuple(mass*a for a in (1,tag,tag,1))
def coeff(u):
    # Tag -1 enters G on [u,1]; tag +1 enters A on [0,u].
    # B=[0,u/2] is included twice and its overlap must be restored with minus sign.
    rows=[row(1-u,-1),row(u,1),row(u/2,1),row(-u/2,1)]
    return tuple(map(sum,zip(*rows)))
def response(Z):
    a,b,c,d=Z
    return d/a-b*c/a**2
u=F(1,4)
Z=coeff(u)
assert Z==(1,-F(1,2),-F(1,2),1)
# Fixed-mark pointwise density/body does not vary inside either tag region.
# All derivatives are in the directed jump of unnormalized moments.
rows_du=[row(-F(1),-1),row(F(1),1),row(F(1,2),1),row(-F(1,2),1)]
du=tuple(map(sum,zip(*rows_du)))
assert du==(0,2,2,0)
a,b,c,d=Z; A,B,C,D=du
mixed_jet=D/a-d*A/a**2-(B*c+b*C)/a**2+2*b*c*A/a**3
assert mixed_jet==2
e=F(1,13)
assert (response(coeff(u+e))-response(coeff(u-e)))/(2*e)==mixed_jet
# If both tagged marked row traces agree at the boundary, their jump is zero.
assert tuple(map(sum,zip(row(F(-1),1),row(F(1),1))))==(0,0,0,0)
print("exact common-denominator jet: Z",Z,"response",response(Z),"boundary derivative",mixed_jet)
print("smooth-only and Z11-only derivatives give 0; restored common tag trace control gives 0")
