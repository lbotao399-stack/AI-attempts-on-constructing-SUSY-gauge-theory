from fractions import Fraction as F
from math import factorial
z=F(694,1000); b=z/2
# c_n <= exp(z²/[4(n+2)]) b^n/n!, n=1.
upper=1/(1-z*z/12)
assert upper<F(1042,1000)
# Bound n>=3 all terms, along odd n use ratio <= b^4/(4*5)^2.
first=upper*upper*b*b
higher=upper*upper*b**6/factorial(3)**2
ratio=b**4/(4*5)**2
odd=first+higher/(1-ratio)
even=F(39,10000)
assert odd<F(132,1000)
assert odd/(1-even)<F(132,1000)
T=((1+even)/(1-even))**2
assert T<F(1016,1000)
# Directed z=0 source moments from one exact conditional slice, outward.
P0=(F('1.17606e-7'),F('1.59361e-7'))
Q0=(F('2.81989e-6'),F('2.94960e-6'))
V0=(F('9.26443e-7'),F('1.00077e-6'))
N0=F('1.96568e-5')
sqQ=F('0.001718')
assert sqQ**2>Q0[1]
N=N0+(T-1)*sqQ
e=F(132,1000)
lo=((1-e*e)*P0[0]+V0[0])/T-T*Q0[1]
hi=T*(P0[1]+V0[1])-Q0[0]/T+N*N
assert F('-1.971e-6')<lo<hi<F('-1.595e-6')
print('odd root envelope',float(odd/(1-even)), 'even normalized ratio',float(T))
print('bounded E N',float(N),'both offdiag mean squares total <=',float(e*e*T*P0[1]))
print('true z=log2 asymmetric SU2 conditional G4',float(lo),float(hi))
