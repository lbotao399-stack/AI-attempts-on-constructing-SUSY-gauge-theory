from math import factorial as fac
from pathlib import Path
from fractions import Fraction as Q
from math import comb
from hashlib import sha256
import json,csv
D=Path('ifleft74-cycle3')
s=Path('ifleft74-loop2/product/cross.py').read_text()
exec(s[s.index("s=(C/"):s.index("B=rd(")].replace("s=(C/'prepare-curve.py')","s=Path('ifleft74-loop2/continuum/prepare-curve.py')"))
def tbl(n):
 z={}
 for i,j,*s in csv.reader((D/f'profile{n}.csv').open()):
  w=list(map(Q,s));assert w[0]>0
  z[int(i),int(j)]=(tuple(w[:2]),tuple(w[2:]))
 assert len(z)==49*73
 return z
A,B=map(tbl,[145,151])
V={k:[common(x,y) for x,y in zip(A[k],B[k])] for k in A}
ww=lambda n:[Q(comb(n,j),2**n)for j in range(n+1)]
p,q=ww(48),ww(72)
def av(vals,w):
 return [plus([sc(v[s],t)for v,t in zip(vals,w)])for s in (0,1)]
X={i:av([V[i,j] for j in range(73)],q)for i in range(49)}
Y={j:av([V[i,j] for i in range(49)],p)for j in range(73)}
Z=av(list(X.values()),p)
def dual(a,b):
 return mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1]))
def absup(q):return max(map(abs,q))
ee,ek,dk=Q(0),Q(0),Q(0)
slope=Q(185)
ex=[]
for i in range(49):
 for j in range(73):
  N,K=dual(V[i,j],Z);d,l=dual(X[i],Y[j])
  a=div(sub(N,d),d)
  v=div(sub(sub(K,l),sc(sub(N,d),slope)),d)
  dk=max(dk,absup(sub(div(l,d),(slope,slope))))
  ee=max(ee,absup(a));ek=max(ek,absup(v))
  ex.append((ee,ek))
# If F/exp/primitive omitted polynomials are kept at whole-chart functional interval,
# normalize and differentiate ratio with a conservative 1e-9 final interval pad.
ee+=Q('1e-9');ek+=ee*dk+Q('1e-9')
E,A,Ak,U,Uk=map(Q,[289,1,5,5,Q(257,8)])
# The i=0 cut was strictly positive. Distinct q-tilted measure remains positive.
ll=ee/(1-ee);gt=ek/(1-ee)
allow=Uk*ll+U*E*(2*ll+ll*ll)+U*gt+2*A*ll*(Ak+A*E)+2*A*(Ak*ll+A*E*(2*ll+ll*ll)+A*gt)
def bs(x,n):return [Q(comb(n,j))*x**j*(1-x)**(n-j)for j in range(n+1)]
direct=[D/f'check-profile{s}.csv' for s in (-1,0,1)]
for c,path in zip((-1,0,1),direct):
 x=Q(c+1,2);t=(1+x)/3
 for tag,*q0 in csv.reader(path.open()):
  if tag!='direct':continue
  i=int(q0[0]);y=(1+Q(3*i,5))/2
  B=[av([V[a,b] for a in range(49)],bs(x,48))for b in range(73)]
  U=av(B,bs(y,72))
  T=Q((1+t*t)**24)
  for j in (0,1):
   q=tuple(map(Q,q0[1+2*j:3+2*j]))
   common(sc(U[j],1/T),q)
print('shape',ul(ee),ul(ek),'same law mixed cost',ul(allow))
print(json.dumps(dict(u2=['-4/5','-5/13'],even_V0=['-1','1'],relative_shape_drift_upper=ul(ee),relative_shape_k_drift_upper=ul(ek),same_law_mixed_cost_upper=ul(allow),all_overlap=len(V),independent_direct_anchor_jet_count=18,formula='A(u,V)A(u*,0)/(A(u,0)A(u*,V)) - 1',sha256={str(p):sha256(p.read_bytes()).hexdigest()for p in [D/'profile.inc',D/'direct.cpp',*direct,*[D/f'profile{n}.csv' for n in (145,151)]]}),indent=2))
