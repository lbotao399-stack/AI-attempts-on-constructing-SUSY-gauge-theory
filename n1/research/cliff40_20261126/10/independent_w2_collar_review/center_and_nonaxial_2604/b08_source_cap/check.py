from fractions import Fraction as F
from math import factorial
import json
e8=sum((F(8**j,factorial(j)) for j in range(65)),F())
e8+= F(8**64,factorial(64))*F(8,65)/(1-F(8,65))
assert e8<3000
eta=F(1,20155392); bmin=1-eta
assert bmin>F(99,100)
# Probability tail based on physical one-bond replicated Q_l
p=lambda l:F(4500*(l+1)**2*4**(l+1),factorial(l+1))
fx=lambda l:(l*(l+2)-399)*p(l)
# For l>=40, (w(l+1)/w(l))*((l+2)/(l+1))^2*4/(l+2)<1/2.
# w(l)=l(l+2)-399=(l-19)(l+21), each decreasing ratio.
rat=F(22,21)*F(62,61)*F(42,41)**2*F(4,42)
assert rat<F(1,2)
casimir=399+sum(fx(l) for l in range(20,40))+2*fx(40)
assert casimir<410
assert 3*casimir<36**2
comm=F(2,8)*3*(8*8+F(72,1)/bmin)
assert comm+9<120
# Source guard: conservative sum both coherent row types and full spin sum.
U=4*36**3*(2*(3*120+3*4))**2
UE=4*36**3*(2*3*120)**2
target=F(25,10**9)
print(json.dumps(dict(casimir_hi_float=float(casimir),electric_local_RMS_hi=120,magnetic_local_RMS_hi=4,
 U_chi_hi=U,U_electric_hi=UE,required_delta_display=float(target**2/(2*U)),
 exact_native_sign_control_required=True,actual_U_measured=False),indent=2))
