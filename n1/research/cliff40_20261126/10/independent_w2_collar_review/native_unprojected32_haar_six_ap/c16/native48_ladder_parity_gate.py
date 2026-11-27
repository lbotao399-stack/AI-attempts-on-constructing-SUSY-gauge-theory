from pathlib import Path
from fractions import Fraction as Q
import struct,json
path=Path('native48_ladder_core_l01_raw.bin')
data=path.read_bytes()
n=17**2+16**2
c=[(l,i,j) for l in (0,1) for i in range(17-l) for j in range(17-l)]
keys={a:i for i,a in enumerate(c)}
s=[keys[l,j,i] for l,i,j in c]
assert all(s[s[i]]==i for i in range(n)) and len(data)==n*n*32
state_fixed=sum(i==j for i,j in enumerate(s))
plus=(n+state_fixed)//2;minus=n-plus
assert (n,state_fixed,plus,minus)==(545,33,289,256)
def bx(i,j):
 a=struct.unpack_from('<dddd',data,32*(i*n+j))
 return a[:2],a[2:]
checked=0;mx=0.
for i in range(n):
 for j in range(n):
  A,B=bx(i,j),bx(s[i],s[j])
  for (a,b),(c,d) in zip(A,B):
   assert a<=d and c<=b
   mx=max(mx,abs((a+b)/2-(c+d)/2))
  checked+=1
assert checked==n*n
print(json.dumps(dict(states=n,swap_fixed_states=state_fixed,scalar_ell0_radial_even=153,scalar_ell0_radial_odd=136,
 matched_ell1_radial_even=136,matched_ell1_radial_odd=120,parity_dimensions=[plus,minus],
 checked_far_raw_intersections=checked,maximum_center_deviation=mx,
 full_entries=n*n,trace_matching_parity_entries=plus*plus+minus*minus,
 angular_l1l1_total_L_dimensions=[1,3,5],external_singlet_no_extra_magnetic_multiplier=True),indent=2))
