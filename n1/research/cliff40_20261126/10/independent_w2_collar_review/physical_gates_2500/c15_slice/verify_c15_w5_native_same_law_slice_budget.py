from fractions import Fraction as F
from math import factorial as f, comb
# Haar S² aligned-axis exact check at r=0.
moment=lambda i: F(0) if i%2 else F(1,i+1)
# E[(1-y²)^2 y^k] exact scalar transverse azimuth contribution.
vals=[sum((-1)**j*comb(2,j)*moment(k+2*j) for j in range(3)) for k in range(5)]
assert vals==[F(8,15),0,F(8,105),0,F(8,315)]
# True threshold for an absolute deterministic angular series remainder.
M=224
tail=F(48)**(M+1)/f(M+1)/(1-F(48,M+2))
assert tail<F(1,10**51)
# Exact interval signer: no positivity if signed center cannot repay
# same-channel K absolute error and all other interval errors.
def sign(lo,hi,e):
 if lo>e:return 1
 if hi<-e:return -1
 return 0
assert sign(F(1,100),F(2,100),F(1,1000))==1
assert sign(F(1,100),F(2,100),F(1,10))==0
assert sign(F(-2,100),F(-1,100),F(1,1000))==-1
# Arithmetic smoke radius: inequality exact, constants not measured from a native deck.
def debit(s,g,R,cap):
 l=(1+s/g)**7776
 return l*96*R**95*s/(g*(g-s))+(l-1)*cap
g=F(1,54); r=F(1,10**12)
assert debit(r,g,1,1)<F(1,10000)
assert debit(2*r,g,1,1)>debit(r,g,1,1)
print("PASS exact S² contraction, deterministic signed angular error, conditional mass-radius arithmetic")

