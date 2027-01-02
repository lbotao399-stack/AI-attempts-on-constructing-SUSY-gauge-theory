from fractions import Fraction as F
from itertools import product
from math import exp,log,isclose
calls=[]
keys=('C','energy','ell','Pr','absent')
choice={'C':'raw','energy':'short','ell':'raw','Pr':'rare1','absent':None}
v={('C','raw'):F(3,7),('energy','short'):F(-2,7),('ell','raw'):F(5,9),('Pr','rare1'):F(-4,11)}
def read(k,b):calls.append((k,b));return v[k,b]
p=F(1)
for k in keys:
 if choice[k] is not None:p*=read(k,choice[k])
assert p==F(3,7)*F(-2,7)*F(5,9)*F(-4,11)
assert len(calls)==len(set(calls))==4
E=F(2,5);a=E*E*p
assert a==F(4,25)*p
for b in [F(-2,5),F(0),F(7,5)]:
 for chi in [F(0),F(1,3),F(1)]:
  h=(b-1)*chi
  assert 1+h==1+chi*(b-1)
  assert (1+h)+(-h)==1
for h in [0.1,0.5,0.9]:
 for J in [0.25,0.6,0.9]:
  raw=exp(h*log(J))-1
  assert isclose(raw,J**h-1)
  assert not isclose(raw,h*J-1)
  assert not isclose(raw,h*(J-1))
B=3;cut=2;n=2
cols=list(product(range(-B,B+1),repeat=2))
keep=[(q,r) for q in cols for r in cols if sum(map(abs,q))>cut or sum(map(abs,r))>cut]
assert len(keep)==len(cols)**2-sum(sum(map(abs,q))<=cut for q in cols)**2
assert ((3,0),(1,0)) in keep and ((1,0),(3,0)) in keep
assert (3%n,0)==(1%n,0)
assert ((1,0),(1,0)) not in keep
cnt=0
for vals in product([F(-2,3),F(0),F(5,7)],repeat=6):
 A=vals[:3];Bv=vals[3:];u=F(3,2)
 def prod(xs):
  p=F(1)
  for x in xs:p*=x
  return p
 assert u*abs(prod(A)-prod(Bv))<=prod(abs(b)+u*abs(a-b) for a,b in zip(A,Bv))-prod(map(abs,Bv));cnt+=1
print('PASS',cnt,'scalar telescope choices; distinct physical ordered ell and profile convention checks')
