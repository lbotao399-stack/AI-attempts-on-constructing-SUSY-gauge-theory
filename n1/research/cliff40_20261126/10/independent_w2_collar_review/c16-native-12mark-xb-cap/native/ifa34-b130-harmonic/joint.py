import sys;sys.set_int_max_str_digits(100000)
from fractions import Fraction as Q
from pathlib import Path
from math import factorial as fact
from functools import lru_cache
import contextlib,io,json
from hashlib import sha256
src=Path('ifa34-b130-jcap/check.py');P={'__file__':str(src)}
with contextlib.redirect_stdout(io.StringIO()):exec(src.read_text(),P)
g=P['g']; j=P['j']; z=P['nxt']; x=P['P']['x'];co=g['co'];nb=g['nb']
A=dict(P['A']);v=(5,7,4,3); A[v]=(Q(1),Q(0),Q(0),Q(0))
own={f:(set(T),m) for f,T,m in g['groups']['B'] if z in T}
assert len(own)==8 and sum(m for T,m in own.values())==2
shared=set(own)&set(P['additions'])
assert shared=={('even',(5,6,2,3))}
assert set().union(*(T for T,m in own.values()))=={j,z,v}
vpath=Path('ifa34-b130-harmonic/join-transfer.json')
vt=json.loads(vpath.read_text())
sw=('even',(5,7,3,3))
assert sw in own
# Represent u=z[0], w=z[2], t=z[1]; source first/second jets need t powers <=2.
I=lambda x:{(0,0,0):Q(x)} if x else {}
axes=[{tuple(1 if i==k else 0 for i in range(3)):Q(1)} for k in range(3)]
u,w,t=axes
def plus(*ps):
 o={}
 for p in ps:
  for h,a in p.items():o[h]=o.get(h,Q(0))+a
 return {h:a for h,a in o.items()if a}
def sc(p,c):return {h:a*c for h,a in p.items()if a*c}
def mul(p,q):
 o={}
 for (i,j,k),a in p.items():
  for (h,l,m),b in q.items():
   if k+m>2:continue
   x=(i+h,j+l,k+m);o[x]=o.get(x,Q(0))+a*b
 return o
def polyjet(argument,nmax,coeff,der=0,kpow=1):
 x=I(1);a={};b={}
 for n in range(der,nmax+1):
  c=coeff(n)*Q(fact(n),fact(n-der))
  a=plus(a,sc(x,c));b=plus(b,sc(x,c*kpow*n));x=mul(x,argument)
 return a,b
def dual(A,B):
 a,b=A;c,d=B
 return mul(a,c),plus(mul(b,c),mul(a,d))
def ds(A,s):return mul(A[0],s),mul(A[1],s)
def jd(A,B):
 z,s,u=A;Z,S,U=B
 a,b,c=dual(z,U),dual(s,S),dual(u,Z)
 return dual(z,Z), tuple(plus(p,q) for p,q in zip(dual(z,S),dual(s,Z))),tuple(plus(p,sc(q,2),r)for p,q,r in zip(a,b,c))
coef=lambda n:Q(1,4**n*fact(n)*fact(n+1))
pc=I(1);null=({},{});J=((pc,{}),null,null)
for (typ,y),(V,nm) in sorted(own.items()):
 if typ=='bond' or (typ,y)==sw:continue
 un=[co(y,v)for v in nb(y) if v not in V]
 assert all(co(y,v)==(1,0)for v in V)
 h0=sum(i for i,c in un)+sum(A[a][0]for a in V-{z})
 h2=sum(A[a][2]for a in V-{z});assert all(A[a][1]==0==A[a][3] for a in V-{z})
 G=plus(I(1+h0*h0+h2*h2),sc(u,2*h0),sc(w,2*h2))
 e0=polyjet(G,24,coef,kpow=2)
 a=sum(i*c for i,c in un); b=-sum(i*c*c for i,c in un)
 e1=e2=null
 if nm:
  assert a==-1 and b==-1 and nm==1
  G1=sc(t,2*a);G2=plus(I(2*a*a+2*b*h0),sc(u,2*b))
  f1=polyjet(G,24,coef,1,2);f2=polyjet(G,24,coef,2,2)
  e1=ds(f1,G1)
  P1=ds(f1,G2);P2=ds(f2,mul(G1,G1))
  e2=tuple(plus(a,b)for a,b in zip(P1,P2))
 J=jd(J,(e0,e1,e2))
bare=[co(*y)for typ,y in own if typ=='bond']
assert sorted(bare)==[(1,-1),(1,0),(1,0)]
E,EK=polyjet(sc(u,3),40,lambda n:Q(1,fact(n)))
s1=sc(t,-1);s2=sc(u,-1)
B1=mul(E,s1);B2=mul(E,plus(s2,mul(s1,s1)))
J=jd(J,((E,EK),(B1,mul(plus(E,EK),s1)),(B2,plus(mul(plus(E,EK),s2),mul(plus(sc(E,2),EK),mul(s1,s1))))))
@lru_cache(None)
def df(n):return 1 if n<=1 else n*df(n-2)
# E x_1^(2a)... = products (2a-1)!! / (2^n (n+1)!).
def avg(p):
 return sum(Q(2*df(i-1)*df(j-1)*df(k-1),df(i+j+k+2))*a for (i,j,k),a in p.items()if not(i%2 or j%2 or k%2))
H=[[[Q(z) for z in L]for L in A]for A in vt['coefficients']]
vpoly=lambda x:{(i,0,0):a for i,a in enumerate(x) if a}
HH=[tuple(map(vpoly,A))for A in H]
r2=plus(I(1),sc(mul(u,u),-1))
P2=sc(plus(sc(mul(t,t),3),sc(r2,-1)),Q(1,2))
H1=ds(HH[1],t)
H2=tuple(plus(a,b)for a,b in zip(HH[2],ds(HH[3],P2)))
J=jd(J,(HH[0],H1,H2))
raw=[avg(a) for B in J for a in B];assert raw[2]==raw[3]==0
# All Taylor primitive value-densities have relative factor error, F positive >=1.
ef=max(4*Q(51*64**(25-d)*fact(25),4**25*fact(25)*fact(26)*fact(25-d))for d in range(3))
ee=2*Q(41*3**41,fact(41))
rel=10**11*(64*ef+100*ee)
# dyadic coefficient rounding is uniform physical absolute error in all channels;
# positive exact small-sector weights bound the contraction amplification.
rerr=Q(vt['round_uniform'])
assert raw[0]>0 and rel<1
tail2=(raw[0]*rel+rerr*3000**4*21*1000)/(1-rel)
out=[(a-tail2,a+tail2)for a in raw];assert out[0][0]>0
out[2]=out[3]=(Q(0),Q(0))
aa,dd,jm=g['log'](out)
print(json.dumps(dict(next_fully_haar=z,second_fully_haar=v,third_fully_haar=[5,8,5,3],v_transfer_sha=sha256(vpath.read_bytes()).hexdigest(),shared_j_factor=list(shared),exterior={str(j):list(map(str,A[j])),'identity_controls':vt['remaining_anchored']},contraction_scope='six true full Haar odds; merge independently checks exact factor ownership',marks=5,raw_exact=[list(map(str,a))for a in out],raw_approx=[list(map(float,a))for a in out],absolute_pad=float(tail2),J_interval=list(map(float,jm))),indent=2))
