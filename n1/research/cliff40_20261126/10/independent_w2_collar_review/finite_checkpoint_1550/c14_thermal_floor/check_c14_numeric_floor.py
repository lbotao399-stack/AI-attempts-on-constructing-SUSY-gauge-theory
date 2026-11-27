from fractions import Fraction as F
from math import factorial, log,log1p
j=20
h=sum((F(16)**i/F(factorial(i)*factorial(i+1))) for i in range(j+1))
t=F(16)**(j+1)/F(factorial(j+1)*factorial(j+2))
hh=h+t/(1-F(16,(j+2)*(j+3)))
j=50
e=sum(F(8)**i/factorial(i) for i in range(j+1))
eu=e+F(8)**(j+1)/factorial(j+1)/(1-F(8,j+2))
assert F(3,100)<h/eu and hh/e<F(1,25)
q=F(124416,165887)
# safe elementary logs via rational exp-tail checks
def exp_lo(x,n=60): return sum((x**i)/factorial(i) for i in range(n+1))
assert exp_lo(F(18,5))>F(100,3) # log(.03)>-3.6
assert exp_lo(F(1))>F(1,1-q*q) # log(1-q²)>-1
assert exp_lo(F(17,2))>12*343 # log(r³/12)>-8.5
# ln(.04)<-3 follows e^3<25 by a geometric series tail.
assert exp_lo(F(1))>2
assert exp_lo(F(3),30)+F(3)**31/factorial(31)/(1-F(3,32))<25
sv=q/(3*(1-q)); assert sv<F(10001,10000)
# log(max(1,sv))<1e-4
P=648;d=1296
I= -F(17,2)*P-F(64,49)*P-F(d,2)
J=16*P+F(d,2)-3*180
M=3*d+F(d,10000)
floor=-F(18,5)*P+4*I-2*J-d-6*M
print(float(floor)); assert floor> -76000
print('exact exponent lower',floor,'a0 interval',float(h/eu),float(hh/e))
li=P*(log(F(1,12*343))-64/49)+648*log1p(-float(q)**2)
lj=16*P-648*log1p(-float(q)**2)+180*log(.04)
lm=3*d+d*max(0,log(float(sv)))
print('approx stronger proof budget (not outward logs)',P*log(.03)+4*li-2*lj-d*log(2)-6*lm)
