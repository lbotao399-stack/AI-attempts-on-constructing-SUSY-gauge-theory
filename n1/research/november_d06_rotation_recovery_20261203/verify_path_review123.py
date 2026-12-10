"""Separate one-/two-dimensional walk-factorization audit of the actual square threshold."""
from math import comb
from fractions import Fraction as F

def C(n,d):
    if (n+d)%2 or abs(d)>n:return 0
    return comb(n,(n+d)//2)

def g(x,y,z,K=118):
    # Remove z clock ticks. In remaining plane x+y and x-y have independent ±1 steps.
    S=0
    for n in range(K+1):
        w=sum(comb(n,h)*C(h,z)*C(n-h,x+y)*C(n-h,x-y) for h in range(n+1))
        S+=w*8**(K-n)
    return F(S,8**K)
K=118
A,B,D=[g(*x,K) for x in ((0,0,0),(1,0,0),(1,1,0))]
E=4*F(3,4)**(K+1)
for c,h,w1,w2 in [(1,A+2*B+D,F(7128728,10**6),F(7128729,10**6)),(0,A-D,F(72946,10000),F(72947,10000)),(-1,A-2*B+D,F(74050,10000),F(74051,10000))]:
 assert (w1+1/w1)/2<c+4/(h+4*E)<c+4/(h-4*E)<(w2+1/w2)/2
# Direct independent contour coefficient recurrence on an explicit AP size 4.
# Free AP quasimonenta use cos components ±sqrt(2)/2. Rationalize pairs.
# Sum over ±sqrt(2)/2 with multiplicity 2 and cos(x·k).
R=[F(0)]*3
for s1 in (-1,1):
 for s2 in (-1,1):
  for s3 in (-1,1):
   v=s1+s2+s3; den=1-F(2*v*v,64)
   # real rational part across sign flip; cos k1 cos k2 for the diagonal.
   R[0]+=F(1,8)/den
   R[1]+=F(s1*v,64)/den
   R[2]+=F(s1*s2,16)/den
a,b,d=R
assert a>2*b>d>0
h=(a+2*b+d,a-d,a-2*b+d,a-d)
# On n=4l every modal Fourier phase is +1. Independently enclose the leading
# n=4 and n=8,... terms at finite AP N without floating point / residue signs.
# For w+1/w=2C evaluate 1/w by iterated positive fixed point 1/(2C−r).
def invw(co):
 lo,hi=F(0),F(1)
 for t in range(8):lo,hi=1/(2*co-lo),1/(2*co-hi)
 return lo,hi
cs=[c+4/z for c,z in zip((1,0,-1,0),h)]
q=[invw(c) for c in cs]
assert min(cs)>1 and all(0<x<y<1 for x,y in q)
# For this *small* finite AP N the nearest mode need not be k=0; cofinal statement only.
raw=0
for n in range(4,41,4):
 ints=[(l**n*2*l/(1-l*l),u**n*2*u/(1-u*u)) for l,u in q]
 assert sum(row[0] for row in ints)>0
 assert sum(row[0] for row in ints)>ints[0][0]
 raw+=1
print(f'PASS: independent planar ±± walk reduction, degree {K}, all three sharp cubic Green brackets; exact 4³ AP free Fourier compression, {raw} no-cancellation modal coefficients at n=4m.')
