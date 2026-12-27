# Supplementary exact check of PR #938 Lemma 2(b).
# Run with python3 -I -B -W error check_mass.py < check_overlap_ward_numbers_dec26.py
# Independent symbolic tensor contraction, not random plane-wave tests. No claim about Lemma 2(a), (6), or 12.
import ast
from itertools import product
from functools import lru_cache
import sympy as s
import sys
from pathlib import Path
from hashlib import sha1
if not __debug__:
 raise RuntimeError('Assertions must be enabled')
raw=Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else sys.stdin.buffer.read()
assert sha1(b'blob %d\0' % len(raw) + raw).hexdigest() == '82ae13a7e521ce9ca34fec4b87de5ffbbdc65f8a'
base=raw.decode('utf-8')
tables={n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(base).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ('VECTOR','CHIRAL','FIRST','SECOND','MASS','MASSBAR')}
E=s.Matrix([[0,1],[-1,0]])
a,b,c,d,m,r=s.symbols('a b c d m r')
k=s.Matrix([[a,b],[c,d]])
kind=dict(p=(0,0),q=(0,0),F=(0,0),G=(0,0),c=(1,0),C=(0,1),A=(1,1),l=(1,0),L=(0,1),D=(0,0),a=(2,0),b=(0,2))
odd=set('cClL')
@lru_cache(None)
def matchings(n):
 if not n:return ((),)
 return tuple(((0,i),)+tuple((x+1,y+1) for x,y in h)+tuple((x+i+1,y+i+1) for x,y in t) for i in range(1,n,2) for h in matchings(i-1) for t in matchings(n-i-1))
def contraction(up,dn,mu,md):
 return s.prod(E[up[i],up[j]] for i,j in mu)*s.prod(E[dn[i],dn[j]] for i,j in md)
def tensor(name,index,z):
 u,d=kind[name]
 return {(tuple(map(int,f'{index//(2**d):0{u}b}')) if u else (),tuple(map(int,f'{index%(2**d):0{d}b}')) if d else ()):s.S.One}
def curl(T,z,name):
 out={}
 for i,j in product(range(2),repeat=2):
  out[( (i,j),()) if name=='a' else ((),(i,j))]=sum((z[i,x]*T.get(((j,),(y,)),0)+z[j,x]*T.get(((i,),(y,)),0))*E[x,y]/2 if name=='a' else (z[x,i]*T.get(((y,),(j,)),0)+z[x,j]*T.get(((y,),(i,)),0))*E[x,y]/2 for x,y in product(range(2),repeat=2))
 return {u:v for u,v in out.items() if v!=0}
def deriv(T,z,n):
 for i in range(n):
  T={((a,)+u,(b,)+d):z[a,b]*v for (u,d),v in T.items() for a,b in product(range(2),repeat=2)}
 return T
def entry(word, coeffs, first, second):
 letters=[(i[-1],len(i)-1) for i in word.split()]
 if len(letters)!=2:return 0
 nu=sum(kind[x][0]+der for x,der in letters)
 nd=sum(kind[x][1]+der for x,der in letters)
 mu,md=matchings(nu),matchings(nd)
 value=0
 for reverse in (False,True):
  slots=(second,first) if reverse else (first,second)
  momenta=(-k,k) if reverse else (k,-k)
  tensors=[]
  for (letter,der),(nm,i),z in zip(letters,slots,momenta):
   T=tensor(nm,i,z)
   if letter in 'ab' and nm=='A':T=curl(T,z,letter)
   elif letter!=nm:break
   tensors.append(deriv(T,z,der))
  if len(tensors)!=2:continue
  val=0
  for ((u1,d1),v1),((u2,d2),v2) in product(*[T.items() for T in tensors]):
   w=sum(coeff*contraction(u1+u2,d1+d2,mu[j//len(md)],md[j%len(md)]) for j,coeff in coeffs.items())
   val+=w*v1*v2
  value+=(-1 if reverse and first[0] in odd and second[0] in odd else 1)*val
 return s.expand(value)
def parse(name):
 data=[]
 for x in tables[name].split(';'):
  word,nums=x.strip().split('|')
  if len(word.split())!=2:continue
  if any(w[-1] not in kind for w in word.split()):continue
  data.append((word,{int(i):s.Rational(v) for i,v in (z.split(':') for z in nums.split())}))
 return data
def form(name,names):
 slots=[(name,j) for name in names for j in range(2**sum(kind[name]))]
 return s.Matrix([[sum(entry(word,co,x,y) for word,co in parse(name)) for y in slots] for x in slots])
def gauge(z):
 return s.Matrix([[r/2*sum(z[x,y]*E[x,i]*E[y,j] for x,y in product(range(2),repeat=2)) for i,j in product(range(2),repeat=2)]+[0,m/r,-m/r,0,0]])
for nm in ('ADpqFG','lLcC'):
 X=s.expand(r*r*form('VECTOR',nm)+form('CHIRAL',nm)+m*form('FIRST',nm)+m*m*form('SECOND',nm))
 if nm=='ADpqFG':X=s.expand(X+2*gauge(k).T*gauge(-k))
 print(nm,X,flush=True)
 det=s.factor(X.det(method='domain-ge'))
 expected=32*(r*r*(a*d-b*c)-2*m*m)**6/r**2 if nm=='ADpqFG' else 16*(r*r*(a*d-b*c)-2*m*m)**4
 assert s.expand(det-expected)==0
 print('det',det,flush=True)
for nm in ('pqFG','cC'):
 X=s.expand(form('CHIRAL',nm)+m*(form('MASS',nm)+form('MASSBAR',nm)))
 print(nm,X,flush=True)
 det=s.factor(X.det(method='domain-ge'))
 assert s.expand(det-(4*(a*d-b*c)+m*m)**2)==0
 print('det',det,flush=True)
ghost=s.factor((gauge(k)*s.Matrix([-a,-b,-c,-d,0,m,-m,0,0]))[0])
assert s.expand(ghost+(r*r*(a*d-b*c)-2*m*m)/r)==0
print('ghost',ghost)
print('PASS exact quadratic determinants and gauge pole')
# Negative controls: these edits are made only to local expression data, never to files.
B=s.expand(r*r*form('VECTOR','ADpqFG')+form('CHIRAL','ADpqFG')+m*form('FIRST','ADpqFG')+m*m*form('SECOND','ADpqFG')-2*gauge(k).T*gauge(-k))
assert s.expand(B.det(method='domain-ge')-32*(r*r*(a*d-b*c)-2*m*m)**6/r**2)!=0
print('MUTANT REJECTED: opposite sign for gauge-condition square')
old=tables['FIRST']
assert old.count('l c|0:-2')==1
tables['FIRST']=old.replace('l c|0:-2','l c|0:2')
M=s.expand(r*r*form('VECTOR','lLcC')+form('CHIRAL','lLcC')+m*form('FIRST','lLcC'))
tables['FIRST']=old
assert s.expand(M.det(method='domain-ge')-16*(r*r*(a*d-b*c)-2*m*m)**4)!=0
print('MUTANT REJECTED: opposite sign for l c mass term')
print('PASS 2 exact negative controls')
