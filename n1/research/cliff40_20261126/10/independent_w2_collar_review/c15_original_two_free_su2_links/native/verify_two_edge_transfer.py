from pathlib import Path
p=Path(__file__).resolve().parent/'collar_reference.py'
exec(compile(p.read_text().split("for d in")[0],str(p),'exec'))
from itertools import product,combinations
e1=((0,1,0,0),1);e2=((3,4,3,3),1)
def sh(x,a):return tuple((v+int(i==a))%6 for i,v in enumerate(x))
fs1=[];fs2=[]
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  E={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  assert not({e1,e2}<=E)
  if e1 in E:fs1.append((x,a,b))
  if e2 in E:fs2.append((x,a,b))
assert len(fs1)==len(fs2)==6 and e2[0][1]%3==1
c=F(28,100000); A=F(4,100); B=F(14,1000)
ba=F(15,100);ta=F(11,100)
bb=F(6,1000);tb=F(58,10000)
h=2/(1-2*A)
K=B+c*c*h
BD=bb+ba*h*c
TD=tb+c*h*ta
assert 2*K<1
u=2*BD*TD/(1-2*K)
assert u<F(75,10**6)
g=4*c*c/((1-2*A)*(1-2*B))
# rank 12 double-block determinant; halve log for actual positive Pf.
b=6*g/(1-g)
assert b<F(22,10**7)
l,r,n=calc(u,b)
assert F('-2.425e-6')<l<r<F('-1.095e-6')
print('actual doubly free links exact Schur source and log joint Pf correction',float(u),float(b))
print('directed whole SU2×SU2 conditional z=log2 G4',float(l),float(r))
