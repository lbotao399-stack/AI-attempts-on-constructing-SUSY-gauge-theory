from fractions import Fraction as F
from math import factorial
loglo=2*sum(F(1,3)**(2*k+1)/F(2*k+1) for k in range(12))
loghi=loglo+2*F(1,3)**25/(25*(1-F(1,9)))
assert F(69,100)<loglo<loghi<F(7,10)
M=16
def val(u, mode):
    if mode==0:
      return sum(u**k/F(4**k*factorial(k)*factorial(k+1)) for k in range(M+1))
    return sum(2*k*u**(k-1)/F(4**k*factorial(k)*factorial(k+1)) for k in range(1,M+1))
def upper(u,mode):
    i=M+1
    t=(u**i/F(4**i*factorial(i)*factorial(i+1)) if mode==0 else
       2*i*u**(i-1)/F(4**i*factorial(i)*factorial(i+1)))
    return val(u,mode)+t/(1-F(9,(M+1)*(M+2)))
def moment(c,s,v):
    A=5+2*v*c; B=1+2*v*s
    u=(A*A+B*B)*loglo**2; w=(A*A+B*B)*loghi**2
    assert 0<u<w<36
    return A*loglo*val(u,1)/upper(w,0), A*loghi*upper(w,1)/val(u,0)
rows=[]
for c,s in ((F(1),F(0)),(F(64,1025),F(1023,1025))):
    assert c*c+s*s==1
    r=[moment(c,s,v) for v in (1,-1)]
    rows.append(r)
    print([(float(a),float(b)) for a,b in r])
assert F(707,1000)<rows[0][0][0]<rows[0][0][1]<F(708,1000)
assert F(439,1000)<rows[0][1][0]<rows[0][1][1]<F(440,1000)
assert F(575,1000)<rows[1][0][0]<rows[1][0][1]<F(576,1000)
assert F(600,1000)<rows[1][1][0]<rows[1][1][1]<F(601,1000)
print("PASS true two exterior signs after full S3 orbit and one sign")

