import sympy as s
from functools import lru_cache
d=s.symbols('d'); D=d-1
ku,kw,km,qu,qw,qm=s.symbols('ku kw km qu qw qm')
x,y,z,pk,pq=s.symbols('x y z pk pq')
K=s.Matrix([0,0,0,1,0,0]); Q=s.Matrix([0,0,0,0,1,0]); P=s.Matrix([0,0,0,0,0,1]); U=s.Matrix([1,0,0,0,0,0]); W=s.Matrix([0,1,0,0,0,0]); M=s.Matrix([0,0,1,0,0,0])
G=s.Matrix([[0,2,0,ku,qu,0],[2,0,0,kw,qw,0],[0,0,0,km,qm,1],[ku,kw,km,x,z,pk],[qu,qw,qm,z,y,pq],[0,0,1,pk,pq,1]])
def H(k,q,uk,wk,mk,uq,wq,mq):
  DD=M*uk-U*mk; EE=M*wq-W*mq
  return 2*((wq*mk-mq*wk)*DD-(uk*mq-mk*uq)*EE)+2*mk*mq*(q-k)
H1=H(K,Q,ku,kw,km,qu,qw,qm)
H2=H(P-K,-P-Q,-ku,-kw,1-km,-qu,-qw,-1-qm)
pol=s.expand(-(H1.T*G*H2)[0])
kt,qt=s.symbols('kt qt')
pol=s.Poly(s.expand(pol.subs({km:pk+kt,qm:pq+qt})),ku,kw,kt,qu,qw,qt)
print('MONOMIALS',len(pol.terms()),'rank',max(sum(m) for m,c in pol.terms()),flush=True)
@lru_cache(None)
def pairs(I):
 if not I:return ((),)
 i=I[0]
 return tuple(((i,j),)+tail for j in I[1:] for tail in pairs(tuple(k for k in I[1:] if k!=j)))
@lru_cache(None)
def invmat(n):
 pp=pairs(tuple(range(n)))
 def loops(a,b):
  sets=[{i} for i in range(n)]
  for i,j in a+b:
   A=next(q for q in sets if i in q); B=next(q for q in sets if j in q)
   if A is not B:sets.remove(A);sets.remove(B);sets.append(A|B)
  return len(sets)
 mat=s.Matrix([[D**loops(a,b) for b in pp] for a in pp])
 print('invert',n,len(pp),flush=True)
 return pp,mat.inv(method='DM')
@lru_cache(None)
def avg(mon):
 n=sum(mon)
 if n%2:return 0
 if n==0:return 1
 types=[]
 for i,c in enumerate(mon):types.extend([(i//3,i%3)]*c)
 pp,iv=invmat(n)
 def polar(i,j):
  a,b=types[i][1],types[j][1]
  if a==b==2:return -1
  return 2 if {a,b}=={0,1} else 0
 def inner(i,j):
  a,b=types[i][0],types[j][0]
  return x-pk**2 if a==b==0 else y-pq**2 if a==b==1 else z-pk*pq
 v=s.Matrix([s.prod(polar(i,j) for i,j in p) for p in pp])
 if not any(v):return 0
 w=s.Matrix([s.prod(inner(i,j) for i,j in p) for p in pp])
 return s.factor((v.T*iv*w)[0])
res=s.expand(sum(c*avg(m) for m,c in pol.terms()))
print('avg done',flush=True)
A,B,C,F,E=s.symbols('A B C F E')
res=s.factor(res.subs({x:A,y:B,z:(E-A-B)/2,pk:(1+A-C)/2,pq:(F-1-B)/2}))

bk,bl,K0,L0,M0,k4,l4,kk,ll,kl=s.symbols('bk bl K0 L0 M0 k4 l4 kk ll kl')
v=bk+s.I*k4; zz=bl+s.I*l4; v0=s.I
N= -2*v0**2*zz*(-v0+zz)*(K0-bk**2)*2/(d-2) -2*v0**2*(v*v0-2*v*zz+v0*zz)*(M0-bk*bl)*2/(d-2)+2*v*v0**2*(-v+v0)*(L0-bl**2)*2/(d-2)-v*zz*(-v+v0)*(-v0+zz)*(2*k4-kk-2*kl+2*l4-ll)
@lru_cache(None)
def pair(m,n):
 if m<0 or n<0:return 0
 if m+n==0:return s.Integer(1)
 if m:return (m-1)*K0*pair(m-2,n)+n*M0*pair(m-1,n-1)
 return (n-1)*L0*pair(0,n-2)
def avg2(m,n):
 if (m+n)%2:return 0
 return pair(m,n)/s.prod(D+2*j for j in range((m+n)//2))
RR=sum(c*avg2(m,n) for (m,n),c in s.Poly(s.expand(N),bk,bl).terms())
k=(1+A-C)/2;l=(1+B-F)/2;cross=(A+B-E)/2
RR=s.cancel(RR.subs({K0:kk-k4**2,L0:ll-l4**2,M0:kl-k4*l4}).subs({kk:A,ll:B,kl:cross,k4:k,l4:l}))
print('COMPARE exact differences',s.factor(res+4*RR),flush=True)

assert s.factor(res+4*RR)==0
print('PASS two d-dimensional angular numerator routes')
