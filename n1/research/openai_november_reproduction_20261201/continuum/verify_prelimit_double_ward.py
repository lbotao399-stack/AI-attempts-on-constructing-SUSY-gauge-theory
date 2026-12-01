from fractions import Fraction as Q
from itertools import product

def clean(a): return {m:c for m,c in a.items() if c}
def add(*ps):
 out={}
 for p in ps:
  for m,c in p.items():out[m]=out.get(m,0)+c
 return clean(out)
def sc(a,p): return clean({m:a*c for m,c in p.items()})
def mon(i):return {1<<i:Q(1)}
def pp(a,b):
 out={}
 for m,c in a.items():
  for n,d in b.items():
   if m&n:continue
   s=sum((n&((1<<i)-1)).bit_count() for i in range(4) if m&(1<<i))
   k=m|n;out[k]=out.get(k,0)+(-1)**s*c*d
 return clean(out)
def mul(*ps):
 out={0:Q(1)}
 for p in ps:out=pp(out,p)
 return out
def der(i,a):
 return {m^(1<<i):(-1)**((m&((1<<i)-1)).bit_count())*c for m,c in a.items() if m&(1<<i)}
def th(a):
 out={}
 for m,c in a.items():
  inds=[i for i in range(4) if m&(1<<i)]
  tg=[mon(i^2) for i in reversed(inds)]
  out=add(out,sc(c,mul(*tg)))
 return out
def rd(i,a):
 r=th(der(i,th(a)))
 # R(d)(X) uses parity of the *input*, which is one greater than the output.
 return {m:(-1)**(m.bit_count()+1)*c for m,c in r.items()}
one={0:Q(1)}
checks=nonzero=0
for x,y,z,w in product(range(-2,3),repeat=4):
 p,q,v,h=[mon(i) for i in range(4)]
 S=add(sc(x,mul(p,v)),sc(y,mul(q,h)),sc(z,mul(p,q)),sc(w,mul(v,h)))
 E=add(one,sc(-1,S),sc(Q(1,2),mul(S,S)))
 Z=E.get(15,0)
 if not Z:continue
 om=lambda X:mul(E,X).get(15,0)/Z
 inner=lambda U,V:om(mul(th(U),V))
 F=add(one,mul(p,q))
 d=lambda X:der(0,X);e=lambda X:der(1,X)
 D=lambda X:add(rd(0,X),sc(-1,e(X)))
 Etil=lambda X:add(rd(1,X),sc(-1,d(X)))
 B,Be=D(S),Etil(S)
 A1=om(mul(B,th(F),d(F))); A2=om(mul(Be,th(F),e(F)))
 assert om(D(mul(th(F),d(F))))==A1
 assert inner(d(F),d(F))-inner(F,e(d(F)))==A1
 assert inner(e(F),e(F))-inner(F,d(e(F)))==A2
 assert A1==om(mul(add(d(B),sc(-1,mul(d(S),B))),th(F),F))
 assert A2==om(mul(add(e(Be),sc(-1,mul(e(S),Be))),th(F),F))
 assert inner(d(F),d(F))+inner(e(F),e(F))==inner(F,add(d(e(F)),e(d(F))))+A1+A2
 nonzero+=d(B)!= {} or e(Be)!= {}
 checks+=6
assert nonzero>0
print(f'{checks} exact finite left-Berezin reflection and double-Ward/contact checks')
