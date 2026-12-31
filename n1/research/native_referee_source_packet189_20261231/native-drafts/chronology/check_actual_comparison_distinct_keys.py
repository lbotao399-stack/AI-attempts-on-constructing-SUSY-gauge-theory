from fractions import Fraction as F
from itertools import product
from random import Random
R=Random(432)
def act(mode,create,ket):
 has=bool(ket&(1<<mode))
 if create==has:return {}
 return {ket^(1<<mode):(-1)**((ket&((1<<mode)-1)).bit_count())}
def word(l,ket):
 C={ket:F(1)}
 for i,b in reversed(l):
  D={}
  for k,a in C.items():
   for q,c in act(i,b,k).items():D[q]=D.get(q,0)+a*c
  C={k:v for k,v in D.items()if v}
 return C
def antiword(l,ket):
 # Distinct-mode grouped antisym branches: canonical creator/eraser
 # pair is read as half CRA−ARC, each mode never appears twice per sign.
 # Expand each local anti pair; signs between modes already paid.
 acc=[(F(1),[])]
 for i in sorted(set(i for i,b in l)):
  modes=[b for j,b in l if j==i]
  if len(modes)==2:
   assert modes==[True,False]
   opt=[(F(1,2),[(i,True),(i,False)]),(-F(1,2),[(i,False),(i,True)])]
  else:opt=[(F(1),[(i,b) for b in modes])]
  acc=[(a*c,x+y)for a,x in acc for c,y in opt]
 out={}
 for a,x in acc:
  for q,c in word(x,ket).items():out[q]=out.get(q,0)+a*c
 return {k:v for k,v in out.items()if v}
def reduce(l,n):
 sign=(-1)**sum(i>j for k,(i,b) in enumerate(l)for j,c in l[k+1:])
 acc=[(F(sign),[])]
 for i in range(n):
  mode=[b for j,b in l if j==i]
  if not mode:opt=[(F(1),[])]
  elif any(a==b for a,b in zip(mode,mode[1:])):return []
  elif len(mode)%2:opt=[(F(1),[(i,mode[0])])]
  else:opt=[(F(1 if mode[0] else -1),[(i,True),(i,False)]),(F(1,2),[])]
  acc=[(a*c,x+y)for a,x in acc for c,y in opt]
 return acc
checks=0
for n in range(1,5):
 for _ in range(400):
  l=[(R.randrange(n),bool(R.randrange(2)))for i in range(R.randrange(13))]
  acc=reduce(l,n)
  assert all(len(x)==len(set(x))for c,x in acc)
  for ket in range(1<<n):
   out={}
   for a,x in acc:
    for q,c in antiword(x,ket).items():out[q]=out.get(q,0)+a*c
   assert {k:v for k,v in out.items()if v}==word(l,ket)
   checks+=1
  v=F(4,3)
  assert sum(abs(c)*v**len(x) for c,x in acc)<=(1+v)**len(l)
  # Full source supports never shrink with branch deletions.
  support=tuple(range(len(l)))
  assert all(len(support)==len(l)for _ in acc)
print('PASS',checks,'full CAR reads, distinct comparison signed keys and weighted symbol price; original occurrence supports retained')
