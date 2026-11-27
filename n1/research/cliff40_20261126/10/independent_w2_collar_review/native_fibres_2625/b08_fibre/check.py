from fractions import Fraction as F
from itertools import product
from math import prod
import json
N=36; Vs=N**3
frozen={35,0,1,*range(9,16)}; free=set(range(N))-frozen
assert len(free)==26 and 20 in free
ticks=(10,12,14)
eta=F(1,12*N**4)
def active(b,bump):
 bs=[b+bump*(t==20) for t in range(N)]
 E=[{s:bb**(2-sum(s)) for s in product((0,1), repeat=2)} for bb in bs]
 states=list(E[0]); z=sum(prod(e[s] for e in E) for s in states)
 us={}
 for k in ticks:
  total=F()
  for spin in range(2):
   for s in states:
    t=list(s); t[spin]^=1; t=tuple(t)
    # Oscillator c or c* at centres; the two real time orientations are averaged.
    total+=2*(prod(E[j][s] if j<k else E[j][t] for j in range(N))
       +prod(E[j][t] if j<k else E[j][s] for j in range(N)))/z
  us[k]=total
  assert total==8*(prod(bs[:k])+prod(bs[k:]))/(1+prod(bs))
 delta=(us[10]+us[14])/2-us[12]
 xi=(b*b+b**-2)/2-1
 assert delta==xi*us[12]
 return us,delta
rows={}
for mass in (-eta,F(),eta):
 U,D=active(1+mass,2)
 V,E=active(1+mass,0)
 if mass: assert abs(D-E)>F(1,10**20)
 else: assert D==E==0
 rows[str(mass)]=dict(selected_native_sheet_U12=float(U[12]),selected_native_sheet_Delta=float(D),
    unchanged_Delta=float(E),delta_difference_display=float(D-E),exact_ratio=True)
# external AP neutral Green coefficients in spin ± along all remote side strata
def Gpower(t,s,d):
 j=(d*(s-t))%N
 wrap=(t+d*j-s)//N
 return N-1-j, (-1)**abs(wrap)
for s in free:
 for d in (-1,1):
  for conj in (False,True):
   v=[Gpower(s,k,d) if conj else Gpower(k,s,d) for k in ticks]
   assert len({q for _,q in v})==1 and v[1][0]-v[0][0]==v[2][0]-v[1][0]
   assert abs(v[1][0]-v[0][0])==2
print(json.dumps(dict(free_spatial_time_slices=sorted(free),independent_SU2_link_variables=len(free)*3*Vs,
 conditional_Haar_volume="1",native_high_angle_single_sheet_rows=rows,
 global_ambient=False),indent=2))
