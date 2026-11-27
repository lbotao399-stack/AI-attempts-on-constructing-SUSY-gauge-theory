from cube import *
from math import isqrt
from itertools import combinations
cE,cF=Counter(),Counter()
for a in product(range(N),repeat=3):
 for k in range(3):
  for h in range(3):
   if h==k or a[k]!=0:continue
   b=a; pts=[]
   for j in range(N):
    pts.extend((b,shift(b,h)));b=shift(b,k)
   assert len(set(pts))==2*N
   E=set(q for m in pts for q in cube(m))
   faces=set((m if side==0 else shift(m,t),i,j)
     for m in pts for i,j in combinations(range(3),2) for t in range(3) if t not in (i,j) for side in (0,1))
   assert len(E)==234 and len(faces)==162
   cE.update(E);cF.update(faces)
assert len(cE)==len(cF)==3*N**3 and set(cE.values())=={26} and set(cF.values())=={18}
s=F(9,8); scale=F(13,18); gamma=2*scale
z,r=series(s,scale); zz,rr=series(s,scale*2)
c=raw(z,[1]); G=(raw(zz,[1])+rr)/(c-r)**2
Q=10**24
hi=lambda x:F((x*Q).__ceil__(),Q)
def sqrtu(x):
 return F(isqrt((Q*Q*x).__floor__())+1,Q)
def expu(x,J=120):
 h=F(1);s=h
 for j in range(1,J+1):h*=x/j;s+=h
 h*=x/(J+1)
 return s+h/(1-x/(J+2))
L=15
U=[]; neg=[]
for l,h in enumerate(char(2*L+1)):
 if l==0:U.append(F(1)); neg.append(F(0));continue
 a=raw(z,h); E=r*(l+1); div=(l+1)*(c-r)
 U.append(hi((abs(a)+E)/div))
 neg.append(hi(max(F(0),(-a+E)/div)))
Bmax=hi(expu(gamma*(s+4/s))/(c-r))
d=[hi(sqrtu(u**3)) for u in U]
H=[[hi(d[i]*d[j]*sum((v+1)*U[v] for v in range(abs(i-j),i+j+1,2))) for j in range(L+1)] for i in range(L+1)]
def mv(H,v):return [sum(x*y for x,y in zip(row,v)) for row in H]
v=[F(1)]*(L+1)
for _ in range(8):
 y=mv(H,v)
 v=[max(F(1,10**17),hi(x/y[0])) for x in y]
head=max(x/y for x,y in zip(mv(H,v),v))
dt=hi(sqrtu((sqrtu(G)/(L+2))**3))
tail=Bmax*dt**2
cross=Bmax*dt
assert head>tail
# Class-sector |K3| norm; perturb to original positive pointwise convolution,
# then back to full Hilbert |K3|. Only one upward perturbation needed:
# signed operator <= abs, so class signed max <= class abs.
rho=head+cross**2/(head-tail)
rho+=2*Bmax*max(max(neg)**3,(sqrtu(G)/(2*L+2))**3)
tr=1+sum((l+1)**2*U[l]**3 for l in range(1,2*L+1))+G*sqrtu(G)/(2*L+2)
p=(9*ln(c+r)[1]+2*(17*ln(rho)[1]+ln(tr)[1])/18)/13
x=(F('4.76655131002')-p)/s
B=(12+F(3,1259712))*(3-x)/4
print(json.dumps(dict(tube_shape=[1,2,18],links=234,faces=162,gamma=str(gamma),tilt=str(s),aux_pressure=float(p),chi2_lower=float(x),B_upper=float(B),rho_bound=float(rho),trace_bound=float(tr),residual=float(s*(F('1.3517')-x))),indent=2))
assert x>F('1.05')
assert p<F('3.569489003148') and x>F('1.06405538388') and B<F('5.807835002')
