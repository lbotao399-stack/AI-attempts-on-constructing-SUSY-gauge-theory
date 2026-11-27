from fractions import Fraction as F
import json
V=36**4; b=1-F(1,12*V)
assert b**3>F(100,121)
assert F(16,5)**2>10 and F(9,4)**2>5
assert 21**2>410 and 410+6*21<24**2
cubic=F(11,10)*F(16,5)*288
linear=F(11,10)*F(9,4)*216
electric=6+28+(cubic+linear)/8
assert electric <230
u=4*(2*(3*230+3*4))**2
ue=4*(2*3*230)**2
old=103303102464
g=[{(x-1)%36,x,(x+1)%36} for x in range(36)]
assert all(sum(bool(v&w) for w in g)==5 for v in g)
print(json.dumps(dict(electric_RMS_upper=str(electric),chi_U=u,electric_U=ue,ratio_improvement=old/u,
   target_Delta=float(F(25,10**9)**2/(2*u)),numerical_Gram_measured=False),indent=2))
