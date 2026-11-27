from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).parent
pins={'charge.json':'39d16bcc379734aaed0947e796e35031bfea5b48febb88eabd22be026b54807d',
      'cut.json':'6987fece81f7e16da3671a972fdbdc087fed6969917885010674cb5dc916724d',
      'receipt.json':'b79ddf2ae3c8856022dc57ca0b196e7d8cf0a658b23ad68c02694b8f72604fa2'}
for n,h in pins.items():assert sha256((p/n).read_bytes()).hexdigest()==h
N=36;cap=F(1,20155392);E=F(4,5)
def matched_path_amp(b,j,reverse=False):
 # exact source-to-site entries of (b I-S_AP^±)^-1, sign tracked through the seam
 def lift(k):
  sign=-1 if (k//N)%2 else 1
  return sign if k%N==j else 0
 return sum(b**(N-1-k)*lift(-k if reverse else k) for k in range(N))/(1+b**N)
def y0(b,t):return (matched_path_amp(b,t)+matched_path_amp(b,t,True))/2
native=json.loads((p/'receipt.json').read_text())
res=[]
for row in native['endpoints']:
 m=F(row['m']);b=1+m
 weights=[b*b,b,b,F(1)]
 assert sum(x**N for x in weights)==(1+b**N)**2
 spectator=b**N/(1+b**N)
 # canonical c_up† or c_down† vacuum -> singleton only; creation and the
 # original AP reverse orientation both retain the same positive norm factors.
 for t in (11,13):
  assert matched_path_amp(b,t)==b**(35-t)/(1+b**N)
  assert matched_path_amp(b,t,True)==-b**(t-1)/(1+b**N)
 y1,y2=y0(b,11),y0(b,13)
 tau=-2*E**2*(y1+y2)
 dc=tau+8*(y2-y1)
 c1,c2,t1,t2,s1,s2=map(F,row['physical_marks_exact'])
 assert tau==t2 and dc==s2+2*t2
 if m<0:
  assert spectator*tau>F(191,50)*abs(m)
  assert spectator*dc>F(781,100)*abs(m)
  assert spectator*tau>F(3,40_000_000)
 br=min(b,1/b)
 res.append(dict(m=str(m),ratio=str(br),near_bin=br>=F(99,100),spectator_empty_fraction=float(spectator),
  electric_exact_native_tau2=float(tau),selected_vacuum_singleton_tau2=float(spectator*tau),
  full_exact_native_dc1=float(dc),selected_vacuum_singleton_dc1=float(spectator*dc)))
# Whole negative chart strict linear floors from Bernoulli and powers.
bmin=1-cap
assert bmin**36/(1+bmin**36)>F(499,1000)
tau_lin=12*E**2*bmin**23
mag_lin=4*(1+bmin)*bmin**22
assert F(499,1000)*tau_lin>F(191,50)
assert F(499,1000)*(tau_lin+mag_lin)>F(781,100)
# Bounded computed positive overlap certificate for externally verified states.
# This verifies the bound algebra only: it does not trust/request those states.
def positive_bin_lower(rows):
 total=F(0)
 for rhi,wslo,ulo in rows:
  if not (F(0)<rhi<=1 and wslo>=0 and ulo>=0):
   raise ValueError('ratio/positive matched-overlap certificate invalid')
  total+=2*wslo*ulo*(1-rhi*rhi)/(2*rhi)
 return total
assert positive_bin_lower([(F(9,10),F(1,3),F(1,2))])==F(19,540)
try:positive_bin_lower([(F(9,10),F(1,3),-F(1,2))])
except ValueError:pass
else:raise AssertionError('mismatched signed overlap included')
print(json.dumps(dict(scope='true conditional N36 fixed background, exact source-specific neutral occupation selection, no full interacting transfer spectrum',
 pins=pins,negative_cap_tau2_selected_strict_linear_floor='191/50 * |m|',
 negative_cap_dc1_selected_strict_linear_floor='781/100 * |m|',
 native_occupied_selection='vacuum to either singleton with other spin empty; both AP orientations retained',
 rows=res,actual_interacting_state_overlap_receipts_present=False),indent=2))
