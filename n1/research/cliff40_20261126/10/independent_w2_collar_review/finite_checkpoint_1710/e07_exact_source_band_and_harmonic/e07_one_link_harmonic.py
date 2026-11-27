import sympy as s
from fractions import Fraction as F
# Cartan 1 and color-3 quaternion components, exact native multiplication.
def mul(a,b):return (s.expand(a[0]*b[0]-a[1]*b[1]),s.expand(a[0]*b[1]+a[1]*b[0]))
def inv(a):return(a[0],-a[1])
I=(1,0);w,z=s.symbols('w z',real=True);q=(w,z)
N=6; E=(3,0,0,0); p=(s.Rational(3,5),s.Rational(4,5))
def sh(x,d,h):
 y=list(x);y[d]=(y[d]+h)%N;return tuple(y)
def link(x,d):
 if x==E and d==0:return q
 if x==(4,0,0,0) and d==1:return p
 return I
def path(x,ss):
 a=I
 for d,h in ss:
  if h<0:x=sh(x,d,h);a=mul(a,inv(link(x,d)))
  else:a=mul(a,link(x,d));x=sh(x,d,h)
 return a
def clov(x,m,n):
 st=[(m,1),(n,1),(m,-1),(n,-1)]
 return s.expand(sum(path(x,st[j:]+st[:j])[1]for j in range(4))/2)
# Original J3 is pin-selected temporal difference, Cartan adjoint color3=identity.
G3=s.expand(clov(sh(E,0,1),0,1)-clov(E,0,1))
# J2 at the same spatial root reads F3,F2; d4 coeff of lambda4 color3 is -G3/2.
coef=s.expand(-(clov(E,0,1)-clov(sh(E,0,-1),0,1))/2)
print('F01 t3',clov(E,0,1),'t4',clov(sh(E,0,1),0,1),'J3 delta',G3,'D4 lambda2 color3 coefficient',coef)
# Source B may be made nonzero by independent uniform magnetic 12 flux on t0.
# The local D4 coefficient is unaffected (the middle support t1..5 never sees t0).
stap=[]
for nu in (1,2,3):
 for h in (1,-1):
  x=E
  st=[(0,1),(nu,h),(0,-1),(nu,-h)]
  stap.append(path(x,st)[0])
expo=s.expand(sum(stap))
print('six actual pin-staple trace sum',expo)
assert coef.subs({w:-w,z:-z})!=coef
assert s.expand(expo.subs(z,-z)-expo)!=0
print('PASS original one-link odd and inversion-asymmetric harmonic')
