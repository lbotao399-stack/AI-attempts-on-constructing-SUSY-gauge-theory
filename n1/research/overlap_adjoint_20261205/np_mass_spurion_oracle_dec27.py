from fractions import Fraction as F
# Formal two independent local chiral mass marks, truncated degree (1,1).
# Fourier variable represented by charge exponent in exp(i theta/4).
from itertools import product

def add(a,b):
 c=a.copy()
 for k,v in b.items():c[k]=c.get(k,F(0))+v
 return {k:v for k,v in c.items() if v}
def mul(a,b):
 c={}
 for (i,j,k),v in a.items():
  for (i2,j2,k2),w in b.items():
   if i+i2<=1 and j+j2<=1:
    key=(i+i2,j+j2,k+k2);c[key]=c.get(key,F(0))+v*w
 return {k:v for k,v in c.items() if v}
def scale(a,v):return {k:v*x for k,x in a.items() if v*x}
def inv(a):
 c=a.get((0,0,0),0);assert c
 d=scale(add(a,{(0,0,0):-c}),1/c)
 assert not mul(mul(d,d),d)
 return scale(add(add({(0,0,0):F(1)},scale(d,-1)),mul(d,d)),1/c)
N=0
for s1,s2 in product((-1,1),repeat=2):
 for coeffs in product(range(1,4),repeat=6):
  a,b,c,d,e,f=map(F,coeffs)
  # Neutral W: one mass mark has charge ±2 and no coefficient at trivial center.
  th=2*(s1+s2); Z={(0,0,0):a,(1,1,th):b}; G={(0,0,0):c,(1,1,th):d}; B={(0,0,0):e,(1,1,th):f}; A={(0,0,0):F(7),(1,1,th):F(5)}
  # H = (G/Z)(B/Z)/(A/Z) = GB/(AZ).
  H=mul(mul(G,B),inv(mul(A,Z)));h0=H[(0,0,0)]
  assert H.get((1,1,th),0)/h0==d/c+f/e-F(5,7)-b/a
  assert all(k==0 or (i,j)==(1,1) and k==th for i,j,k in H)
  N+=1
print('PASS:',N,'exact rational neutral ratio / Fourier-harmonic cases')
