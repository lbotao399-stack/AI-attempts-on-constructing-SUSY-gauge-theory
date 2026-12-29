"""Exact formal limit target for one chosen moving closed-SY receiver basis.
Requires pinned primary, alternate and receiver checker files beside this."""
from pathlib import Path
from hashlib import sha256
import runpy
p=Path(__file__).with_name('check_twist_comparison_N8_U_receiver_and_symmetric_axis_dec29.py')
assert sha256(p.read_bytes()).hexdigest()=='587d6db65a5c49bb9dfb66ac3d5737a07041236a293d2a98bb0815f390be81c7'
ns=runpy.run_path(str(p));globals().update(ns)
# Deterministic classical tree complement N8,r3, beginning with BZ and Lref.
E=[U0,Lref]
cols=[delta(e) for e in E]
assert rank(cols)==2
for h in range(5):
 for e in invbasis(h,3,8-2*h) if 8-2*h>=0 else []:
  c=delta(e)
  if rank(cols+[c])>len(cols):
   E.append(e);cols.append(c)
assert len(E)==12
piv,_=rp(cols)
def solve_tree(rhs):
 u={};rhs=dict(rhs)
 while rhs:
  p0=min(rhs);a=rhs[p0];assert p0 in piv
  w,z=piv[p0]
  rhs=add(rhs,sc(w,-a));u=add(u,sc(z,a))
 return add(*(sc(E[j],z) for j,z in u.items()))
yax=cartan(Y8);keyy=next(iter(yax))
def coeffW(v):
 z=add(v,sc(solve_tree(delta(v)),-1))
 assert not delta(z)
 qax=cartan(qfast(z));qratio=qax.get(keyy,0)/yax[keyy]
 assert qax==sc(yax,qratio)
 return -qratio
assert coeffW(U0)==0 and coeffW(Lref)==0
assert coeffW(W0)==1 and coeffW(Lj)==0
HB=hassoc(B)
assert coeffW(HB)==F(2,3)
assert coeffW(Vprim0)==F(-1,16)
# Direct leading U primitive relative to the MOVING first tree column Z⋆B:
# E0(t)=U0+t m1(Z,B)+..., hence the W coordinate of U(t) is
# t coeffW(U1new-m1(Z,B))+...; Λ_t(DW/t)=1 yields Λ_t(S⋆Y)/(2t²).
cU=coeffW(add(primary_U1new,sc(m1pure(Z,B),-1)))
assert cU==F(13,24)
assert coeffW(add(U1h,sc(m1pure(Z,B),-1)))==cU
assert cU/2==F(-1,16)+coeffW(HB)/2==F(13,48)
print('PASS classical tree rank12 includes BZ and Lref; W coordinates H_B=2/3, Vprim0=-1/16')
print('PASS direct closed SY receiver target Λ(S⋆Y)/(b t)=13/48, b=2t, in specified primary moving tree gauge')
print('Scope: formal target, not actual measured receiver; gauge-dependent diagnostic with exact curved W acceptance.')
