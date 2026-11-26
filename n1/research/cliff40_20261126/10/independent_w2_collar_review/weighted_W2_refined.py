from fractions import Fraction as F
from pathlib import Path
import numpy as np
p=np.load(Path(__file__).with_name("weighted_W2_dual_certificate.npz"))
A=p["A"]; s=int(p["scale"]); W=list(map(int,p["weights_right"])); V=list(map(int,p["weights_left"]))
H=[int(27*sum(x!=1 for x in np.unravel_index(k,(3,)*4))) for k in range(81)]
br=[F(sum(int(a)*w for a,w in zip(row,W)),s*wi) for wi,row in zip(W,A)]
bl=[F(sum(int(a)*v for a,v in zip(row,V)),s*vi) for vi,row in zip(V,A.T)]
cR=[F(h*sum(W),w) for h,w in zip(H,W)]
cL=[F(sum(h*v for h,v in zip(H,V)),vi) for vi in V]
gap=F(1957,10000)
from math import comb
C=[F(282843,10**5),F(331104,10**5),F(188562,10**5),F(4,9)]
for j,c in enumerate(C,1):
    assert c*c >= F(sum(comb(4,k)*2**k*comb(k,j)**2 for k in range(j,5)), 81)
# gap < 4-4*cos(pi/10) = 4-sqrt(10+2*sqrt(5)).
assert (F(4)-gap)**2 > 10 and (((F(4)-gap)**2-10)/2)**2 > 5
def score(g,m):
    # Upper ceilings on sqrt(648,888,288,16)/9.
    u=sum(k*m**j for j,k in enumerate(C,1))
    dg=(F(4)+F(282843,10**5))*g+16*g*g
    dm=4*m+2*u+u*u
    # Actual compact base crossing links are identity after collar gauge;
    # the initial link numerator does not change at static comparison.
    assert min(gap-dg, gap-dg-dm)>0
    E=dg/(gap*(gap-dg))
    E+=3*(m/(gap-dg)+(1+m)*dm/((gap-dg)*(gap-dg-dm)))
    return max(b+E*c for b,c in zip(br,cR)),max(b+E*c for b,c in zip(bl,cL))
for a,b in [(10**-8,2*10**-9),(10**-7,2*10**-9),(10**-7,0),(0,10**-7),(1.32*10**-7,2*10**-9)]:
 print(a,b,*map(float,score(F(str(a)),F(str(b)))))
for m in [0,F(2,10**9)]:
 l,h=0,20000
 while h-l>1:
    c=(l+h)//2
    if max(score(F(c,10**11),m))<1: l=c
    else: h=c
 print('threshold grid',str(m),l,h)
l,h=0,20000
while h-l>1:
 c=(l+h)//2
 if max(score(0,F(c,10**11)))<1:l=c
 else:h=c
print('mark-only threshold grid',l,h)
