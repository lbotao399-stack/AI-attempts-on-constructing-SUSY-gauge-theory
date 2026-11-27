from fractions import Fraction as F
from math import factorial,prod
import itertools,json
def bs(n,t):
 x=F(t,2); y=x*x
 a=x**n/factorial(n); s=a
 for k in range(1,180): a=a*y/(k*(k+n));s+=a
 return s,s+a*y/(180*(180+n))/(1-y/(181*(181+n)))
def q(n,t):
 a,b=bs(n+1,t);c,d=bs(1,t);return a/d,b/c
Q=[q(n,8) for n in range(5)]
G24=[sum((n+1)*q(n,32)[k] for n in (2,4,6)) for k in (0,1)]
assert G24[0]>9 and G24[1]<12
p={0:F(5,8),2:F(-5,16),4:F(1,16)}
h=sum(c*c for c in p.values());assert h==F(63,128)
Dlo=sum(c*c/Q[n][1] for n,c in p.items())
Dhi=sum(c*c/Q[n][0] for n,c in p.items())
Ilo,Ihi=[F(120,16**4)*x*h for x in q(4,32)]
assert Ihi/h<F(13,10000)
assert Ilo/h>F(12,10000)
assert Dlo/Ihi>932
E={(x,y,z,0) for x,y,z in itertools.product(range(6),repeat=3) if (y+z)%2==0}
assert len(E)==108
for s in itertools.product(range(6),repeat=3):
 for i,j in ((0,1),(0,2),(1,2)):
  def shift(k):return tuple((x+(u==k))%6 for u,x in enumerate(s))
  four={(*s,i),(*s,j),(*shift(j),i),(*shift(i),j)}
  assert len(four&E)<=1
print(json.dumps({'conditional_G24':[float(x) for x in G24],'conditional_links':len(E),'haar_norm_sq':float(h),'beta8_D_single':[float(Dlo),float(Dhi)],'beta8_t32_I_single':[float(Ilo),float(Ihi)],'normalized_link_ratio':[float(Dlo/Ihi),float(Dhi/Ilo)],'ambient_Gram_warning':'test function not native v; conditional vector only'}))

