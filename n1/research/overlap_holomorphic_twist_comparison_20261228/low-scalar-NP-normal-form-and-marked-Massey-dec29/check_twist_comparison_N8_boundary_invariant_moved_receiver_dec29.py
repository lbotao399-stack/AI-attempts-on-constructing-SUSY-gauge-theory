"""Exact finite formal recalibration in incoming-boundary-annihilating gauge.
Uses pinned original closed-SY checker. No actual lattice measurement."""
from pathlib import Path
from hashlib import sha256
import runpy
p=Path(__file__).with_name('check_twist_comparison_N8_closed_SY_receiver_target_dec29.py')
assert sha256(p.read_bytes()).hexdigest()=='a84cc7ee743396d5574b44d7c46b83f8401624471f972a3eb5678ab7294101b7'
globals().update(runpy.run_path(str(p)))
inc=sum([invbasis(h,1,6-2*h) for h in range(4)],[])
assert len(inc)==2 and rank([delta(x) for x in inc])==2
assert [coeffW(mul(S,x)) for x in inc]==[F(-1),F(0)]
E=[U0,Lref]+[mul(S,x) for x in inc]
cols=[delta(e) for e in E]
assert rank(cols)==4
for h in range(5):
 for e in invbasis(h,3,8-2*h) if 8-2*h>=0 else []:
  c=delta(e)
  if rank(cols+[c])>len(cols): E.append(e);cols.append(c)
assert len(E)==12
piv,_=rp(cols)
# Imported function's module namespace must be changed deliberately:
# rebinding E in this script alone leaves the old reader in use!
coeffW.__globals__["E"]=E
coeffW.__globals__["piv"]=piv
assert all(coeffW(mul(S,x))==0 for x in inc)
assert coeffW(U0)==coeffW(Lref)==0 and coeffW(W0)==1
assert coeffW(HB)==F(2,3)
assert coeffW(Vprim0)==F(-1,16)
assert coeffW(add(primary_U1new,sc(m1pure(Z,B),-1)))/2==F(13,48)
assert coeffW(add(U1h,sc(m1pure(Z,B),-1)))/2==F(13,48)
assert coeffW(Vprim0)+coeffW(HB)/2==F(13,48)
print('PASS old reader boundary W-coordinates (-1,0); updated both zero, rank4 base + incoming products extends to rank12.')
print('PASS unchanged formal H_B=2/3, Vprimitive=-1/16, normalized SY receiver 13/48 in boundary-annihilating gauge.')
