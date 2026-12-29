import itertools
from mpmath import iv
iv.dps=32
I=iv.mpc(0,1);Q=iv.mpf
pi=iv.pi
axes=[[int(i==j) for i in range(4)] for j in range(4)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def eps(a,b,c):return 0 if len({a,b,c})<3 else (1 if (b-a)%3==1 else -1)
def path(mu,nu,base=None):
 x=[0]*4 if base is None else list(base);out=[]
 for a,sg in [(mu,1),(nu,1),(mu,-1),(nu,-1)]:
  out.append((a,sg,[Q(y)+Q(sg*z)/2 for y,z in zip(x,axes[a])]))
  x=[y+sg*z for y,z in zip(x,axes[a])]
 return out
def clover(mu,nu):
 for a,b in [(0,0),(-1,0),(-1,-1),(0,-1)]:
  es=path(mu,nu,[a*x+b*y for x,y in zip(axes[mu],axes[nu])])
  roots=[[y-Q(sg*z)/2 for y,z in zip(x,axes[ax])] for ax,sg,x in es]
  i=next(i for i,r in enumerate(roots) if all(x==0 for x in r));yield es[i:]+es[:i]
def phase(x):return iv.cos(x)+I*iv.sin(x)
def cf1(mu,nu,k,a):
 return sum(sum(sg*phase(dot(k,x)) for ax,sg,x in es if ax==a) for es in clover(mu,nu))/4
def cf2(mu,nu,k,l,a,b):
 z=Q(0)
 for es in clover(mu,nu):
  for j in range(4):
   aj,sj,xj=es[j]
   for i in range(j+1,4):
    ai,si,xi=es[i]
    if aj==a and ai==b:z+=sj*si*phase(dot(k,xj)+dot(l,xi))
    if aj==b and ai==a:z-=sj*si*phase(dot(l,xj)+dot(k,xi))
 return z/4
def cubic(p,q,l,a,b,c):
 z=Q(0)
 for mu in range(4):
  for nu in range(mu+1,4):
   es=path(mu,nu)
   for ijk in itertools.combinations(range(4),3):
    ee=[es[j] for j in ijk]
    for perm in itertools.permutations(range(3)):
     if any(ee[j][0]!=[a,b,c][perm[j]] for j in range(3)):continue
     z+=eps(*perm)*ee[0][1]*ee[1][1]*ee[2][1]*phase(sum(dot([p,q,l][perm[j]],x) for j,(ax,sg,x) in enumerate(ee)))
 return z
def hat(k):return [2*iv.sin(x/2) for x in k]
def K0(k,a,b):
 h=hat(k);return dot(h,h)*int(a==b)-h[a]*h[b]
def Kgf1(p,k,a,b,c):
 hp=hat(p);hk=hat(k)
 return 2*I*(int(a==c)*iv.cos(k[a]/2)*hk[b]+int(b==c)*hp[a]*iv.cos(p[b]/2))
def K1(p,k,l,a,b,c):return cubic([-z for z in p],k,l,a,b,c)+Kgf1(p,k,a,b,c)
def C(k):h=hat(k);return 1/dot(h,h)
def G0(mu,nu,k,a):return C(k)*cf1(mu,nu,[-z for z in k],a)
def G1(mu,nu,p,k,l,a,c):return C(p)*(-cf2(mu,nu,[-z for z in p],l,a,c)-sum(K1(p,k,l,a,b,c)*G0(mu,nu,k,b) for b in range(4)))
def check(z):
 for x in [z.real,z.imag]:
  assert x.a<=0<=x.b and x.a>Q('-1e-24') and x.b<Q('1e-24'),z
k=[pi/4,-pi/2,pi/4,Q(0)];l=[-pi/2,pi/4,Q(0),pi/2];p=[x+y for x,y in zip(k,l)];h=hat(l);co=[iv.cos(x/2) for x in l]
for mu,nu in itertools.combinations(range(4),2):
 for a in range(4):
  check(cf1(mu,nu,k,a)-I*(int(a==nu)*iv.sin(k[mu])*iv.cos(k[nu]/2)-int(a==mu)*iv.sin(k[nu])*iv.cos(k[mu]/2)))
  lhs=sum(-I*h[b]*cf2(mu,nu,k,l,a,b) for b in range(4))
  rhs=2*(-cf1(mu,nu,k,a)+co[a]*cf1(mu,nu,p,a))
  check(lhs-rhs)
print('PASS directed clover 24 linear and 24 moving-link second Ward')
for a in range(4):
 for b in range(4):
  lhs=sum(-I*h[c]*cubic([-z for z in p],k,l,a,b,c) for c in range(4))
  check(lhs+2*(co[a]*K0(k,a,b)-K0(p,a,b)*co[b]))
  lhs=sum(-I*h[c]*K1(p,k,l,a,b,c) for c in range(4))
  check(lhs+2*(co[a]*int(a==b)/C(k)-int(a==b)/C(p)*co[b]))
print('PASS directed Wilson cubic 16 and gauge-fixed Hessian 16 moving-link Ward')
for mu,nu in itertools.combinations(range(4),2):
 for a in range(4):
  lhs=sum(-I*h[c]*G1(mu,nu,p,k,l,a,c) for c in range(4))
  check(lhs+2*co[a]*G0(mu,nu,k,a)-2*G0(mu,nu,p,a))
print('PASS directed complete clover-to-link mixed gauge response Ward 24')
