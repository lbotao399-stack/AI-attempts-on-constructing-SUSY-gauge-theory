from fractions import Fraction as Q

def add(*ds):
 out={}
 for d in ds:
  for k,v in d.items(): out[k]=out.get(k,0)+v
 return {k:v for k,v in out.items() if v}
def scal(a,p):return {k:a*v for k,v in p.items() if a*v}
def prod(p,q):
 out={}
 for i,a in p.items():
  for j,b in q.items():
   if i&j:continue
   s=(-1)**sum(((j&((1<<r)-1)).bit_count()) for r in range(4) if i>>r&1)
   out[i|j]=out.get(i|j,0)+s*a*b
 return add(out)
def diff(i,p):
 return add({k^(1<<i):v*(-1)**((k&((1<<i)-1)).bit_count())
             for k,v in p.items() if k>>i&1})
def th(p):
 out={}
 for k,v in p.items():
  ix=[(r+2)%4 for r in reversed(range(4)) if k>>r&1]
  s=(-1)**sum(u>v for j,u in enumerate(ix) for v in ix[j+1:])
  out[sum(1<<r for r in ix)]=s*v
 return add(out)
def exp(p):
 p2=prod(p,p)
 return add({0:1},p,scal(Q(1,2),p2))
def R(d):
 return lambda p: add(*(scal((-1)**k.bit_count(),th(d(th({k:v})))) for k,v in p.items()))
def d(p):return diff(0,p)
def e(p):return prod({3:1},diff(1,p))
rd,re=R(d),R(e)
ct=0
for s in map(Q,range(-4,5)):
 S={3:s,12:-s}
 W=exp(scal(-1,S))
 om=lambda p:prod(W,p).get(15,0)
 B=lambda X:prod(exp(S),{15^j:om(X({j:1}))/Q(prod({15^j:1},{j:1})[15]) for j in range(16)})
 bd,be,brd,bre=map(B,(d,e,rd,re))
 for k in range(16):
  X={k:1}
  for f,b in zip((d,e,rd,re),(bd,be,brd,bre)):
   assert om(f(X))==om(prod(b,X))
   ct+=1
  assert om(prod(brd,X))==om(prod(th(bd),X))
  assert om(prod(bre,X))==om(prod(th(be),X))
  assert om(add(d(e(X)),e(d(X))))==om(prod(add(d(be),e(bd)),X))
  ct+=3
 for x in map(Q,range(-3,4)):
  F={0:1,3:x}
  C=prod(th(F),F)
  D,Dt=add(brd,scal(-1,be)),add(bre,scal(-1,bd))
  full=add(d(D),e(Dt),scal(-1,prod(bd,D)),scal(-1,prod(be,Dt)))
  norms=lambda A:om(prod(th(A),A))
  lhs=norms(d(F))+norms(e(F))
  ac=om(prod(th(F),add(d(e(F)),e(d(F)))))
  assert lhs==ac+om(prod(full,C))
  assert lhs==norms(prod(bd,F))+norms(prod(be,F))
  ct+=2
print(f'{ct} exact finite exterior Ward, reflection, anticommutator and product checks')
