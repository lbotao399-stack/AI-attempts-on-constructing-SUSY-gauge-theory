"""Finite Wilson conditional-star checks; no simulation or continuum assertion."""
from fractions import Fraction as F
from math import comb, factorial as fac
from itertools import product

def dot(x,y): return sum(i*j for i,j in zip(x,y))
def qm(p,q):
    a,b,c,d=p; h,i,j,k=q
    return a*h-b*i-c*j-d*k,a*i+b*h+c*k-d*j,a*j+c*h+d*i-b*k,a*k+d*h+b*j-c*i
def qc(p): return (p[0], *(-x for x in p[1:]))
def add(L): return tuple(map(sum,zip(*L)))
I=(1,0,0,0); U=[I]+[tuple(F(y,5) for y in x) for x in ((4,3,0,0),(4,0,3,0),(4,0,0,-3),(3,4,0,0),(-4,0,3,0))]
def df(n):
    d=1
    for k in range(n,0,-2):d*=k
    return d
def coeffs(j):
    return [(2*j-2*h,(-1)**h*comb(2*j-h,h)*2**(2*j-2*h)) for h in range(j+1)]
def haar(a,k,c,r):
    if (a+k)%2:return F(0)
    p=1
    for l in range((a+k)//2):p*=4+2*l
    return sum(F(comb(a,h)*comb(k,h)*fac(h)*df(a-h-1)*df(k-h-1),p)*c**h*r**((k-h)//2) for h in range(min(a,k)+1) if (a-h)%2==0)
count=0
for t in range(24):
    ss=[qm(U[(t*i+i+1)%6],U[(t+i*i+1)%6]) for i in range(6)]
    P=ss[t%6]; S=add(ss); r=dot(S,S); c=dot(P,S)
    SR=add([qm(x,qc(P)) for x in ss]); assert SR[0]==c and dot(SR,SR)==r
    assert qm(P,qc(P))==I
    for j in range(6):
        cs=coeffs(j)
        for k in range(19):
            left=sum(ck*haar(m,k,c,r) for m,ck in cs)/fac(k)
            if k<2*j or k%2: right=0
            else:
                h=(k-2*j)//2
                right=sum(ck*c**m*r**((k-m)//2) for m,ck in cs)*F(1,2**k*fac(h)*fac(2*j+1+h))
            assert left==right, (t,j,k,left,right)
            count+=1
# Build the actual six spectator triples, including negative directions and seam (N=8).
def shift(x,mu,n,N=8):return tuple((v+(n if i==mu else 0))%N for i,v in enumerate(x))
inc=0
for x in [(0,)*4,(7,)*4,(1,4,7,2)]:
  for mu in range(4):
    y=shift(x,mu,1); strands=[]
    for nu in range(4):
      if nu==mu:continue
      strands += [[(x,nu),(shift(x,nu,1),mu),(y,nu)],[(shift(x,nu,-1),nu),(shift(x,nu,-1),mu),(shift(y,nu,-1),nu)]]
    assert len({e for path in strands for e in path})==18
    for p in strands:
      mult={e:0 for s in strands for e in s}
      for q in strands:
        if q!=p:
          for e in p+q:mult[e]+=1
      assert sorted(mult.values())==[1]*15+[5]*3
      assert sum(F(m,6)**2 for m in mult.values())==F(5,2)
      inc+=1
# Bessel pole separation, alternating-series bounds. Tail terms decrease after truncation.
def J_partial(n,x,L):return sum((-1)**h*F(x,2)**(n+2*h)/fac(h)/fac(n+h) for h in range(L+1))
assert J_partial(1,3,7)>0 and J_partial(1,4,8)<0
for j in range(1,101): assert F(4*4,4*(2*j+2))<=1
# Uniform elementary contour/analytic-strip constants; geometric exp & cosh/sinh tails.
def eg(x): return 1/(1-x)  # e**x upper bound, x>=0 below 1
x=F(6,1000)
assert (eg(x)-1)/x<F(1007,1000)
t=F(53,1000)
assert F(1,2)+t*t/(24*(1-t*t))<F(501,1000)
assert (1+t*t/(6*(1-t*t)))**2<F(1002,1000)
p=F(31,1000); l=F(26,5)
assert (l-p)**2-p*p>F(516,100)**2
assert (6+p)*p/F(516,100)<F(4,100)
assert F(1007,1000)/F(516,100)<F(196,1000)
assert (6+p)*F(501,1000)+F(4,100)**2*F(1002,1000)/(2*F(516,100))<F(303,100)
assert F(16,100)/F(303,100)<t and 90*F(196,1000)**2<F(346,100)
print(f"PASS: {count} exact S³ Haar/Bessel reanchored Taylor coefficients; {inc} torus star rosters and exact flat squared costs; J1 sign bracket and 100 harmonic noncancellations; rational contour/tube/physical-power margins.")
