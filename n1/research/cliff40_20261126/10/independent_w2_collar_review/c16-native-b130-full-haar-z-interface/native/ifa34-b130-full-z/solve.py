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
 if typ=='bond':continue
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
raw=[avg(a) for B in J for a in B];assert raw[2]==raw[3]==0
# Per primitive even star, Taylor tails and all individual Z/K/S/M/U/T tails.
# Normalize all factor absolute jets by same safe cap; |F^(j)| <= e^8/4^j (j<=2).
eps=lambda j,d:sum(Q((2*n+1)**d * 64**(n-j)*fact(n),4**n*fact(n)*fact(n+1)*fact(n-j)) for n in range(25,27))*2
Ftail=max(eps(j,1)for j in range(3));Etail=2*Q(41*3**41,fact(41))
# For even star G1<=2 and |G2|<=16, the largest derivative error <=20*Ftail; bare <=5*Etail.
tail2=36*(5*20*Ftail+5*Etail)* 3000**4 * 21 * 43 * 6
out=[(a-tail2,a+tail2)for a in raw];assert out[0][0]>0
out[2]=out[3]=(Q(0),Q(0))
aa,dd,jm=g['log'](out)
print(json.dumps(dict(next_fully_haar=z,shared_factor=list(shared),exterior={str(j):list(map(str,A[j])),str(v):[1,0,0,0]},new_factors=sorted(set(own)-shared),marks=2,raw_exact=[list(map(str,a))for a in out],raw_approx=[list(map(float,a))for a in out],absolute_pad=float(tail2),J_interval=list(map(float,jm))),indent=2))
