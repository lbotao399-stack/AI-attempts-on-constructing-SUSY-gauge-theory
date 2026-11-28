from fractions import Fraction as F
from pathlib import Path
from math import factorial
d=Path(__file__).resolve().parent
s=d/'verify_native_axial_projection.py'; en={'__file__':str(s)}
exec(compile(s.read_bytes(),str(s),'exec'),en)
# Safe actual log2 interval, exact Taylor lower / geometric upper.
def elo(x,N):
 return sum(x**j/factorial(j) for j in range(N+1))
def ehi(x,N):
 return elo(x,N)+x**(N+1)/factorial(N+1)/(1-x/(N+2))
assert ehi(F(69,100),12)<2<elo(F(694,1000),12)
eta=F(1,10**5)
k2=1-F(4,3)*eta**2
assert k2>0
c2=(F(69,200)**2)/2
lead=F(8,9)*c2*c2*k2*k2
# c_n<=1.03 (z/2)^n / n! for n>=4 (Bessel positive series).
u=F(347,1000)
assert 1/(1-u*u/6)<F(103,100)
assert u*u*F(25,256)<F(1,80)
tail=(F(103,100)*u**4/factorial(4))**2*4**4/3/(1-F(1,80))
assert lead-tail>F(3,1000)
print('PASS exact all-radius even class transfer: I_eta(r)/r > .003 for 0<r<=1; lead/tail',float(lead),float(tail))
