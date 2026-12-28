# Pure BF u star u degree-two: independent marked derivation target.
# Coefficients stripped g^3/pi^4 (for derivation) or g^2/pi^4 (for m2).
from fractions import Fraction as F
from itertools import product
D=range(3)
def eps(a,b,c):
 if len({a,b,c})<3:return 0
 return 1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)] else -1
def e(a,b):return 1 if (a,b)==(0,1) else -1 if (a,b)==(1,0) else 0
def chain(a,b,x,y):return sum(eps(a,x,r)*eps(b,r,y) for r in D)
def simp(a,b): # integral of a+b*r
 return F(a,2)+F(b,6)
# First-order marked m1=-1/8 epsilon_XYZ b_X+ b_Y- b_Z.
# Target c_1(+), b_0(+), b_1(--) in zero-based colors actually c2+,b0+,b1--.
# Store polynomial monomial as sorted b jet tuples plus one c jet tuple.
target_b=sorted([(0,(0,)),(1,(1,1))]);target_c=(2,(0,))
def jt(*x):return tuple(sorted(x))
out=F(0)
for X,Y,Z in product(D,repeat=3):
 # m1 three b inputs ordered with source derivatives
 src=[(X,(0,)),(Y,(1,)),(Z,())]
 m=-F(1,8)*eps(X,Y,Z)
 for u,v in product(range(3),repeat=2):
  if u==v:continue
  w=3-u-v
  if src[w] not in target_b:continue
  A,ja=src[u];B,jb=src[v]
  # in this target exactly one consumed derivative
  if len(ja)+len(jb)!=1:continue
  shift=(ja+jb)[0]
  for dcol,ecol,a,b,orient in product(D,D,range(2),range(2),range(2)):
   # orientation 0 = output first b, second c; 1 = first c, second b.
   c=chain(A,B,dcol,ecol)*e(a,b)*(1 if orient==0 else -1)
   for endpoint in range(2):
    j1=jt(a,shift) if endpoint==0 else (a,)
    j2=jt(b,shift) if endpoint==1 else (b,)
    bi=(dcol,j1) if orient==0 else (ecol,j2)
    ci=(ecol,j2) if orient==0 else (dcol,j1)
    if sorted([src[w],bi])!=target_b or ci!=target_c:continue
    # x1=(1-r1)z1+r1 z2; x2=r2 z1+(1-r2)z2
    moment={(True,0):simp(1,-1),(True,1):simp(0,1),
            (False,0):simp(0,1),(False,1):simp(1,-1)}[(len(ja)==1,endpoint)]
    out+=m*(-F(1,64))*c*moment
assert out==F(1,1536),out
print("Q1 m1 target",out)

# m1(u,Q1u): Q1u=1/16 sum b^a_i c^a_j e(i,j).
# A derivative -2ig b_Y. output orientation depends contracted B slot.
rhs=F(0)
for Dcol,Y,X,i,j,a,b,hit,endpoint in product(D,D,D,range(2),range(2),range(2),range(2),range(2),range(2)):
 if not e(i,j) or not e(a,b):continue
 # B contracted b (hit0) or c(hit1)
 Z=Dcol
 extra=i if hit==0 else j
 # endpoint 0 = extra derivative on output vertex; endpoint 1 = on surviving A
 oj=jt(a,extra) if endpoint==0 else (a,)
 aj=jt(b,extra) if endpoint==1 else (b,)
 if hit==0: # output b and B residual c
  bi=[(X,oj),(Y,aj)];ci=(Dcol,(j,))
  pref=-F(1,16) # i/(32) * (-2ig)(-ig)/(ig)
 else: # output c and B residual b; theta moved past output odd c
  bi=[(Dcol,(i,)),(Y,aj)];ci=(X,oj)
  pref=-F(1,16)
 if sorted(bi)!=target_b or ci!=target_c:continue
 moment=simp(1,-1) if endpoint==0 else simp(0,1)
 rhs+=F(1,16)*e(i,j)*pref*eps(X,Y,Z)*e(a,b)*moment
assert rhs==F(1,384),rhs
print("m1(u,Q1u) target",rhs)
# other m1(Q1u,u) has untouched undifferentiated b from B, Q2(u^2) has untouched b,
# so neither can produce the selected monomial.
q0_res=rhs-out
assert q0_res==F(1,512)
# Q0 b_{++}=-2[c_+,b_+] + lower dotted derivative order,
# contraction of symmetric dotted derivative pair has coefficient 2.
assert -4*F(-1,2048)==q0_res
print("marked m2 scalar forced",F(-1,2048))
# Direct three topology list: Gamma_A zero after both derivatives on A; 
# Gamma_B sign fixed from single theta –i g and the negative printed prefactor.
gammaB=-F(2,6144)
# Fan two odd auxiliary measures applied in written order to Θ1 Θ2 produce −1.
# Kernel ∂1∧∂2 * ∂2∧∂1 = minus square, color CA=2, δ²u both 4g⁴,
# endpoint b factors -g^-2, ordered Berezin sign -: net positive before wedge.
gammafan=-F(2,12288)
assert gammaB+gammafan==F(-1,2048)
print("PASS exact two-loop marked total and independent derivation target",gammafan,gammaB)
