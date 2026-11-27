from fractions import Fraction as Q
from decimal import Decimal
from math import factorial
from pathlib import Path
import json
from native48_rational_gram_api import plus,neg,times
D=Path(__file__).parent
sides=[1,2,4,8,16,32]
def read(m):
 return json.loads((D/f'native48_axial_multi_{m}.json').read_text(),parse_float=Decimal)
raw={i:read(i) for i in sides+[3,63]}
assert all(x['Z']==raw[63]['Z'] and x['Zk']==raw[63]['Zk'] for x in raw.values())
n=23;v=Q(8*n**3*16**n,factorial(n)*factorial(n+1));eps=v/(1-Q(16*(n+1)**3,(n+1)*(n+2)*n**3))
r=10**8*eps;assert r<Q(31,10**7)
wide=lambda a:(Q(a[0])-r,Q(a[1])+r)
D0={m:wide(v['mixed']) for m,v in raw.items()}
scale=lambda x,a:times(x,(a,a))
S=(sum(D0[m][0] for m in sides),sum(D0[m][1] for m in sides))
cross=plus(D0[63],neg(S))
t=Q(7,6)
diag=plus(scale(D0[1],t*t),D0[2])
coupled=plus(diag,scale(plus(D0[3],neg(plus(D0[1],D0[2]))),t))
assert D0[63][1]<Q(-2558,1000) and cross[0]>Q(4557,10**4)
assert diag[1]<Q(-725,10000) and coupled[0]>Q(19,1000)
def e(v):
 sc=10**10
 return [str(Q(v[0]*sc//1,sc)),str(Q(-(-v[1]*sc//1),sc))]
print(json.dumps(dict(six_native_marks_flow=e(D0[63]),isolated_negative_mark=e(D0[2]),
                    standalone_sum=e(S),native_cross_only=e(cross),
                    two_actual_marks_amplitudes=['7/6','1'],weighted_diagnostic_no_cross=e(diag),
                    weighted_diagnostic_coupled=e(coupled),same_Z_Zk=True,analytic_tail_per_run=str(r),
                    frozen_native8_not_full85=True),indent=2))
