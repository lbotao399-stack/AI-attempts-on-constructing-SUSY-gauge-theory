from itertools import product
def add(a,b,sgn=1):
 c=dict(a)
 for k,v in b.items(): c[k]=c.get(k,0)+sgn*v
 return {k:v for k,v in c.items() if v}
def E(T,j):
 r={}
 for (z,s),v in T.items():
  if s>>j&1:continue
  w=list(z);w[j]=0
  r=add(r,{(tuple(w),s):v})
 return r
def h(T,j):
 r={}
 for (z,s),v in T.items():
  if s>>j&1:continue
  sign=(-1)**(s&((1<<j)-1)).bit_count()
  for a in (range(z[j]) if z[j]>=0 else range(z[j],0)):
   w=list(z);w[j]=a
   r=add(r,{(tuple(w),s|(1<<j)):v*sign*(1 if z[j]>=0 else -1)})
 return r
def D(T):
 r={}
 for (z,s),v in T.items():
  for j in range(4):
   if not (s>>j&1):continue
   sign=(-1)**(s&((1<<j)-1)).bit_count()
   w=list(z);w[j]+=1
   r=add(r,{(tuple(w),s^(1<<j)):v*sign})
   r=add(r,{(z,s^(1<<j)):v*sign},-1)
 return r
def H(T):
 r={}
 for j in range(4):
  Tj=T
  for k in range(j+1,4):Tj=E(Tj,k)
  r=add(r,h(Tj,j))
 return r
n=0
for z in product(range(-2,3),repeat=4):
 for s in range(16):
  # passive endpoint exponent 7 included and untouched
  T={(z+(7,),s):1}
  left=add(D(H(T)),H(D(T)))
  EE=T
  for j in range(4):EE=E(EE,j)
  assert left==add(T,EE,-1)
  assert all(w[-1]==7 for w,_ in H(T))
  n+=1
print(n,'exact all-exterior-degree max-axis Laurent homotopy and passive endpoint diagnostics; PASS')
