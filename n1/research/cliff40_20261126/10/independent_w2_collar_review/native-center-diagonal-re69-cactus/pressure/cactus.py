from cube import *
from itertools import combinations
from collections import Counter
F0=17
CE,CF=Counter(),Counter()
for a in product(range(N),repeat=3):
 for k in range(3):
  if a[k]:continue
  j,l=(i for i in range(3) if i!=k)
  for s,t in product((-1,1),repeat=2):
   pts=[tuple((x+r*(s if u==j else t if u==l else 0))%N for u,x in enumerate(a)) for r in range(F0)]
   bb=[{tuple((x+u*(i==j)+v*(i==l))%N for i,x in enumerate(b)) for u,v in product((0,1),repeat=2)} for b in pts]
   assert len(set.union(*bb))==52
   assert all(len(a&b)==(1 if r+1==q else 0) for r,a in enumerate(bb) for q,b in enumerate(bb) if r<q)
   cubes=[tuple((x+z*(i==k))%N for i,x in enumerate(w)) for w in pts for z in range(N)]
   E={e for w in cubes for e in cube(w)}
   FS={(w if side==0 else shift(w,h),i,j) for w in cubes for i,j in combinations(range(3),2) for h in range(3) if h not in (i,j) for side in (0,1)}
   assert len(E)==2160 and len(FS)==1530
   CE.update(E);CF.update(FS)
assert len(CE)==len(CF)==3*N**3 and set(CE.values())=={480} and set(CF.values())=={340}
s=F(17,16);gamma=F(24,17)
z,r=series(s,gamma/2);zz,rr=series(s,gamma);c=raw(z,[1]); G=(raw(zz,[1])+rr)/(c-r)**2
from math import factorial
L=12
hi=lambda x:F((10**24*x).__ceil__(),10**24)
H=[]
for l,q in enumerate(char(2*L+1)):
 a=raw(z,q); H.append(F(1) if not l else hi((abs(a)+r*(l+1))/((l+1)*(c-r))))
T=[[hi(H[i]**2*H[j]**2*sum((u+1)*H[u] for u in range(abs(i-j),i+j+1,2))) for j in range(L+1)] for i in range(L+1)]
def mv(M,v):return [sum(x*w for x,w in zip(row,v)) for row in M]
v=[F(1)]*(L+1)
for _ in range(8):
 y=mv(T,v);v=[max(F(1,10**14),hi(x/y[0])) for x in y]
rho=max(x/y for x,y in zip(mv(T,v),v))
b=gamma*(s+4/s)
weight=hi((sum(b**i/factorial(i) for i in range(100))+b**100/factorial(100)/(1-b/101))/(c-r))
dt=G/(L+2)**2
rho+= (weight*dt)**2/(rho-weight*dt**2)
p=(85*ln(c+r)[1]+17*((N-1)*ln(rho)[1]+2*ln(G)[1])/N)/120
chi=(F('4.76655131002')-p)/s
B=(12+F(3,1259712))*(3-chi)/4
assert chi>F('1.09')
print(json.dumps(dict(native_square_count=17,native_links_per_block=2160,native_faces_per_block=1530,per_link_mult=480,per_face_mult=340,gamma=str(gamma),tilt=str(s),aux_upper=float(p),chi2_lower=float(chi),B_upper=float(B),residual=float(s*(F('1.3517')-chi))),indent=2))
