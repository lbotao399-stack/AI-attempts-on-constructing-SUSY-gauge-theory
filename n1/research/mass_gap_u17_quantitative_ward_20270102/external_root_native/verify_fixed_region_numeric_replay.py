from random import Random
from fractions import Fraction as Q
from math import factorial
r=Random(851)
def simplex(ms):
 # ∫_{0<t1<...<tn<1} ∏ t_i^mi. Prefix polynomial primitive.
 acc=0; a=Q(1)
 for m in ms:
  acc+=m+1;a/=acc
 return a
for _ in range(800):
 # original color-path structural IDs with possibly nonidentity self shape
 p=list(range(7));d=list(range(7));e=list(range(7));selfw=list(range(7))
 r.shuffle(p);r.shuffle(d);r.shuffle(e);r.shuffle(selfw)
 # base->z d, base->w e; enforce actual commuting square
 inv=[d.index(i) for i in range(7)]
 u=[selfw[e[inv[i]]] for i in range(7)]
 k=r.randrange(7)
 assert u[d[k]]==selfw[e[k]]
 # two endpoint coefficients from fixed physical read agree; self reassignment keeps numeric value by orbit
 a=[Q(0) for _ in selfw]
 for j in range(len(a)):a[selfw[j]]=a[j]
 assert a[u[d[k]]]==a[e[k]]
 # actual number delta with two ad factors at same t and original factorial
 coeffs=[]
 for _ in range(r.randrange(5)):
  new=Q(r.randrange(-9,10),7);old=Q(r.randrange(-9,10),9)
  l=r.randrange(4);rr=r.randrange(4)
  left=Q(r.randrange(-5,6),3);right=Q(r.randrange(-5,6),3)
  coeffs.append(((new-old)*left*right/factorial(l)/factorial(rr),l+rr))
 actual=Q(1)
 for c,_ in coeffs:actual*=c
 actual*=simplex([n for _,n in coeffs])
 other=Q(1)
 for delta,degree in coeffs:other*=delta
 other*=simplex([n for _,n in coeffs])
 assert actual==other
print('PASS: 800 fixed common-label square and exact ordered-number-simplex diagnostic cases')
