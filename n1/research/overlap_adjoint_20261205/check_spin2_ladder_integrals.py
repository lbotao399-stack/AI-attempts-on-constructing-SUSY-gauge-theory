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

ep=s.symbols('e'); dd=4-2*ep
poly=s.Poly(res,A,B,C,F,E)
@lru_cache(None)
def gs(a,n):
 n=int(n)
 return s.sympify(s.prod(a+i for i in range(n))) if n>=0 else s.Integer(1)/s.prod(a-i for i in range(1,-n+1))
@lru_cache(None)
def jratio(n):
 return s.factor(gs(2*ep,n)*gs(1-2*ep,-n)/gs(1+ep,n)/gs(2-3*ep,-n))
@lru_cache(None)
def bubblecoef(n):
 # tensor bubble normalized J11, F^0 only
 out={}
 for j in range(n+1):
  for h in range((n-j)//2+1):
   m=n-j-h
   c=s.factorial(n)/s.factorial(j)/s.factorial(2*h)/s.factorial(n-j-2*h)*4**h*s.factorial2(2*h-1)/s.prod(dd+2*i for i in range(h))
   c*=gs(dd/2,j+h)*gs(ep,-j-h)
   for l in range(m+1):
    k=j+h+l; bshift=j+h+m
    z=c*s.binomial(m,l)*(-1)**l*gs(1-ep,k)*gs(1-ep,bshift)/gs(2-2*ep,k+bshift)
    out[k]=out.get(k,0)+z
 return {k:s.factor(v) for k,v in out.items()}
@lru_cache(None)
def reduceI(a,b,c,f,e):
 if e<=0:
  if not (a==b==c==f==1):return (0,0,0)
  n=-e
  c0=sum(s.binomial(n,2*h)*s.Rational(-1,2)**(n-2*h)*s.Rational(1,4)**h*s.factorial2(2*h-1)/s.prod(dd-1+2*i for i in range(h)) for h in range(n//2+1))
  return (s.factor(c0),0,0)
 if a==b==c==f==1:return (0,0,1)
 if a<=0 and c<=0 or b<=0 and f<=0:return (0,0,0)
 if a==c==1: a,b,c,f=b,a,f,c
 if a<=0: a,b,c,f=c,f,a,b
 assert a==1 and c<=0
 if f<=0:return (0,0,0)
 assert f==1
 rr=sum(v*jratio(b-k-1) for k,v in bubblecoef(-c).items())
 return (0,s.factor(rr),0)
sums=[0,0,0]; counts=[0,0,0]
for mon,c in poly.terms():
 rr=reduceI(*(1-u for u in mon))
 c=s.factor(c.subs(d,dd))
 for i,v in enumerate(rr):
  if v:
   sums[i]+=c*v;counts[i]+=1
print('REDUCTION counts',counts,flush=True)
sums=[s.factor(v) for v in sums]
print('Sums',sums,flush=True)
print('eps coefficients',[(s.simplify(v.subs(ep,0)),s.simplify(s.diff(v,ep).subs(ep,0))) for v in sums],flush=True)

assert counts==[3,28,1]
assert [(s.simplify(v.subs(ep,0)),s.simplify(s.diff(v,ep).subs(ep,0))) for v in sums]==[
 (s.Rational(-41,45),s.Rational(104,675)),
 (s.Rational(2,3),s.Rational(-113,150)),
 (s.Rational(-4,15),s.Rational(26,225))]
from fractions import Fraction as R
# Bare Laurent coefficient: J11=1/e+2-Gamma, J1e1=1/(2e)+(3-Gamma)/2.
double=R(-41,45)+R(2,3)*R(1,2)
single_no_euler=R(-41,45)*4+R(104,675)+R(2,3)*R(5,2)+R(-113,150)*R(1,2)
assert double==R(-26,45) and single_no_euler==R(-5941,2700)
ladder_finite=15*(single_no_euler-double*R(77,20))
assert ladder_finite==R(13,36)
assert 15*double==R(-26,3)
cO=R(-31,36)-1+R(5,3)+ladder_finite
assert cO==R(1,6)
assert R(5,3)-1+2+15*double==-6
assert R(-8,3)-(cO+2)/2==R(-15,4)
assert -2-(cO-R(2,3)+4)/2==R(-15,4)
assert R(2,3)-cO/2==R(7,12)
assert -(cO-R(2,3))/2==R(1,4)
print('PASS exact residues, nonlocal finite term, MS/DR conversion')
