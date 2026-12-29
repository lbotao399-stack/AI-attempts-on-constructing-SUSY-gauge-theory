"""Exact formal recalibration for the effective-X-orthogonal tree gauge.
No physical first-positive measurement or exact H_Y construction."""
from pathlib import Path
from hashlib import sha256
import runpy
p=Path(__file__).with_name('check_twist_comparison_N8_boundary_invariant_moved_receiver_dec29.py')
assert sha256(p.read_bytes()).hexdigest()=='167e75e92701c78562fc417b9bff39af36f8f2db603cf25d23a1f39fdd1eb1e9'
globals().update(runpy.run_path(str(p)))
axis=cartan(Xaxis); key=next(iter(axis))
def chi(A):
    v=cartan(mul(S,A)); r=v.get(key,0)/axis[key]
    assert v==sc(axis,r)
    return r
def read(v):
    u=cartan(v); r=u.get(key,0)/axis[key]
    assert u==sc(axis,r)
    return r
# X outgoing complement can include the exact S⋆(Z⋆B) source:
A0=mul(S,U0)
assert chi(U0)==0 and delta(A0) and delta(A0)==mul(mul(mul(S,S),S),B)
assert chi(W0)==6
# At finite t use exact Pi_X and chi_t to remove the W direction.
# The free adjusted columns below have unchanged independent tree images.
E=[add(a,sc(W0,-chi(a)/6)) for a in E]
assert all(chi(a)==0 for a in E) and E[0]==U0
cols=[delta(a) for a in E];assert rank(cols)==12
piv,_=rp(cols)
coeffW.__globals__["E"]=E;coeffW.__globals__["piv"]=piv
assert coeffW(W0)==1
Udiff=add(primary_U1new,sc(m1pure(Z,B),-1))
assert chi(Udiff)==F(-1,4)
assert coeffW(Udiff)==F(-1,24)
assert coeffW(Udiff)/2==F(-1,48)
assert not cartan(m1pure(S,U0)) and not cartan(mul(S,m1pure(Z,B)))
assert not cartan(mul(Z,Y1)) and not cartan(m1pure(Z,Y0))
assert read(hassoc(Y0))==F(-4)
assert read(add(mul(Z,Y1),m1pure(Z,Y0),sc(m1pure(S,U0),-1),sc(mul(S,m1pure(Z,B)),-1),hassoc(Y0)))==F(-4)
assert 12*F(-1,48)-F(-4)==F(15,4)
print("PASS exact X-complement outgoing S(ZB), chi(W0)=6; adjusted formal receiver -1/48, remainder -4, combine 15/4.")
