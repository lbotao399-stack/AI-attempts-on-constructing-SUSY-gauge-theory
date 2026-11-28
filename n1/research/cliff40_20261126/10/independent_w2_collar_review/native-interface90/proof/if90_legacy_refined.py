from fractions import Fraction as Q
from itertools import combinations
from math import factorial,prod
bb=lambda l:Q(2,2**l*factorial(l+1)*prod(range(1,2*l+2,2)))
E=1216;Smax=14;Sextra=400
a=Q('.043356');b=Q('.0009452');b1,b2,b3=Q('.070557'),Q('.002139'),bb(3)

def ang(A,B):
 # Power A of refined h6 ratio; power B of universal h2 ratio.
 L=A+B; top=[3*a**A*b1**B,5*b**A*b2**B,14*bb(3)**L]
 return sum(top), L*sum(c*k for c,k in zip(top,(26,28,30)))

U={1:ang(2,0),2:ang(4,0),3:ang(1,1),4:ang(4,0),5:ang(1,1)}
def AD(X,Y):return X[0]+Y[0],X[1]+Y[1]
def MD(X,Y):return X[0]*Y[0],X[0]*Y[1]+X[1]*Y[0]
def pro(xs):
 z=(Q(1),Q(0))
 for x in xs:z=MD(z,x)
 return z
# Physical near A--A1 angular correlation across the two genuine ring paths.
# Short two h6 + two primitive, primitive λ1/λ0 <=1/3, λ_l/λ0 <=2/(2l+1)!!.
short=3*a**2*Q('.314')**2+5*b**2*Q('.072')**2+14*bb(3)**2*Q('.0101')**2
long=ang(2,2)[0] # two h6 + two h2, omit weakening from modified positive parallel section
xi=short+long+short*long
cal=xi/(1-xi)
assert cal<Q('.0032')
pairs={(1,2):ang(6,0),(1,3):ang(5,1),(1,4):ang(8,0),(1,5):ang(5,1),
       (2,3):ang(7,1),(2,4):ang(10,0),(2,5):ang(7,1),
       (3,4):ang(5,1),(3,5):MD(ang(2,2),(cal,2000*cal)),(4,5):ang(5,1)}

# sixth coupler: h6,h2,primitive; its leaf is integrated into auxiliary B.
p1,p2,p3=Q('.314'),Q('.072'),Q('.0101')
a3=bb(3)
modes=[(a,b1,p1),(b,b2,p2),(a3,b3,p3)]
def ap(A,B,Pn,extra=0):
 z=[3*modes[0][0]**A*modes[0][1]**B*modes[0][2]**Pn,
    5*modes[1][0]**A*modes[1][1]**B*modes[1][2]**Pn,
    14*modes[2][0]**A*modes[2][1]**B*modes[2][2]**Pn]
 return sum(z),sum(z[j]*( (A+B)*(26+2*j)+Pn*(5+j)+extra) for j in range(3))
U[6]=ap(1,1,1)
# Exact native A--B and A1--B short and long paths. Long A--A1 has two h6
# and two h2 plus positive middle arc with thermal cap96, then short arm to B.
Sp,Lp=ap(1,0,1),ap(3,2,1,96);C=MD(Sp,Lp)
Vv=ap(2,2,1)
N=AD(AD(ap(3,2,2),ap(5,4,2,96)),MD(Vv,C))
A_B=(N[0]/(1-C[0]),N[1]/(1-C[0])+N[0]*C[1]/(1-C[0])**2)
assert A_B[0]<Q('6.1e-6')
pairs.update({(1,6):ap(5,1,1),(2,6):ap(7,1,1),(3,6):A_B,(4,6):ap(5,1,1),(5,6):A_B})
# Triple (3,5,6): independent arms only conditional on common B with the long
# closing A--A1 temporarily monopolar, then restore its pointwise correction.
Llong=(long,500*long)
er=(2*long/(1-long),2*Llong[1]*(1+long)/(1-long)**2)
inner=AD(MD(MD(ap(2,1,1),ap(2,1,1)),U[6]), MD(MD(MD(U[3],U[5]),U[6]),er))

old=(1,3,4,5,6)
base={i:(ang(4,0) if i in (1,4) else U[i]) for i in old}
# With both x and x' independent clean, old q1/q4 always transmit their directions.
tt=ss=(Q(0),Q(0))
for n in range(2,6):
 for J in combinations(old,n):
  B=pro(base[j] for j in J)
  tt=AD(tt, (pairs[J] if n==2 else inner if J==(3,5,6) else B))
  ss=AD(ss,B)
m=(2*a**3+a);h=m*a**2;f=Q(1,6)
g=2*f*m*(2*a**4+2*a*b1+a*b1*p1)/3
gk=2*f*m*(208*a**4+104*a*b1+57*a*b1*p1)/3
g+=2*m*f*ss[0];gk+=2*m*f*ss[1]
# Native shared even t: normalized pair corrections PP, PT_x, PT_x' and
# triple H (at least one high mode, because 111 parity is exactly zero).
P1=ap(1,0,1);T1=ap(2,0,1)
ph=(P1[0]-3*p1*a,P1[1]-93*p1*a);th=(T1[0]-3*p1*a*a,T1[1]-171*p1*a*a)
# ap(1,0,1) first (2l+1)*a*p1=a; ap(2,0,1) first=a².
HH=AD(MD((Q(2),Q(0)),pro([P1,ph,T1])),pro([P1,P1,th]))
assert HH[0]<Q('1.735e-6') and HH[1]<Q('.000212')
# Product includes any subset of the five old angular interactions.
tt=AD(tt,pro([HH]+[AD((Q(1),Q(0)),U[j]) for j in old]))
bbound=pro([HH]+[AD((Q(1),Q(0)),U[j]) for j in old])
g+=2*m*f*bbound[0];gk+=2*m*f*bbound[1]
# Pure near PP: both x and x' available for clean transfer unless the
# corresponding old hinge is angular-active. Only-one old scalar factor vanishes.
tt=AD(tt,ap(6,0,2))
for n in range(1,6):
 for J in combinations(old,n):
  B=pro([ap(2+2*int(1 not in J)+2*int(4 not in J),0,2)]+[U[j] for j in J])
  if n>=2:tt=AD(tt,B)
  g+=2*m*f*B[0];gk+=2*m*f*B[1]
# Cross PT at one clean near endpoint and true detached c.
for near,other in ((1,4),(4,1)):
 r=a**3*p1**2
 g+=2*h*f*r/3;gk+=2*h*f*88*r/3
 for n in range(1,6):
  for J in combinations(old,n):
   if n==1:
    i=J[0]
    B=ap(5,0,2) if i==near else ap(9,0,2) if i==other else ap(6,1,3 if i==6 else 2)
   else:
    B=pro([ap(3+2*int(near not in J),0,2)]+[(base[j] if j==other else U[j]) for j in J])
   tt=AD(tt,B)
   g+=2*m*f*B[0];gk+=2*m*f*B[1]
t,tk=tt
assert t<Q('4e-5') and g<Q('.00065')
err=(t,E*t+tk,Smax*t+g,(E*Smax+Sextra)*t+Smax*tk+(E+500)*g+gk)

print('refined old angular t,tk,g,gk',*[float(q) for q in (t,tk,g,gk)])