import random,itertools as it
rng=random.Random(946)
N=7
def add(*ps):
 d={}
 for p in ps:
  for m,c in p.items():d[m]=d.get(m,0)+c
 return {m:c for m,c in d.items()if c}
def sc(p,c):return {m:c*v for m,v in p.items()if c*v}
def mul(p,q):
 d={}
 for a,c in p.items():
  for b,v in q.items():
   if a&b:continue
   n=sum((b&((1<<i)-1)).bit_count()for i in range(N)if a>>i&1)
   d[a|b]=d.get(a|b,0)+c*v*(-1)**n
 return {m:c for m,c in d.items()if c}
def prod(ps):
 z={0:1}
 for p in ps:z=mul(z,p)
 return z
def der(p,i):return {m^(1<<i):c*(-1)**((m&((1<<i)-1)).bit_count())for m,c in p.items()if m>>i&1}
def homo(a):
 m=[x for x in range(1<<N)if x.bit_count()%2==a]
 return add(*[{x:rng.choice([-2,-1,1,2])}for x in rng.sample(m,3)])
def op(C,V,W):
 return add(*[mul(V[i],der(W,i))for i in range(N)],*[mul(p,der(der(W,j),i))for (i,j),p in C.items()])
def bracket(C,A,B,a):
 return sc(add(*[mul(p,mul(der(A,i),der(B,j)))for (i,j),p in C.items()]),2*(-1)**a)
fail_mut=0
for case in range(250):
 C={}
 for i,j in it.combinations(range(N),2):
  if rng.randrange(3):continue
  v=homo(1);C[i,j]=v;C[j,i]=sc(v,-1)
 V=[homo(0)for _ in range(N)]
 for m in [2,3,4,5]:
  p=[rng.randrange(2)for _ in range(m)];O=[homo(a)for a in p]
  full=op(C,V,prod(O))
  sing=add(*[sc(prod(O[:i]+[op(C,V,O[i])]+O[i+1:]),(-1)**sum(p[:i]))for i in range(m)])
  pair=[];mut=[]
  for i,j in it.combinations(range(m),2):
   L=bracket(C,O[i],O[j],p[i])
   y=prod(O[:i]+[L]+O[i+1:j]+O[j+1:])
   ex=sum(p[:i])+p[j]*sum(p[i+1:j])
   pair.append(sc(y,(-1)**ex));mut.append(sc(y,(-1)**(ex+sum(p[i+1:j]))))
  assert full==add(sing,*pair),(case,m)
  fail_mut+=full!=add(sing,*mut)
print('all-word exact exterior PASS',250*4,'mutant failures',fail_mut)
assert fail_mut>0
