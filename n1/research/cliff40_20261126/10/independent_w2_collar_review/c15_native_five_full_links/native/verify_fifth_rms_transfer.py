from pathlib import Path
p=Path(__file__).resolve().parent/'collar_reference.py'
exec(compile(p.read_text().split('for d in')[0],str(p),'exec'))
from itertools import product,combinations
from math import factorial
edges=[((0,1,0,0),1),((3,4,3,3),1),((3,4,2,3),1),((3,4,4,3),1),((3,3,4,5),2)]
def sh(x,i):return tuple((t+int(j==i))%6 for j,t in enumerate(x))
ends={v for x,a in edges for v in (x,sh(x,a))}
assert len(ends)==10 and all(x[a]%3==1 for x,a in edges)
live=set(edges); fs=[set() for _ in edges]
nonflat={((0,1,0,0),2),((1,0,0,0),0),((0,1,1,0),1)}
for x in product(range(6),repeat=4):
 for a,b in combinations(range(4),2):
  E={(x,a),(sh(x,a),b),(sh(x,b),a),(x,b)}
  for j,e in enumerate(edges):
   if e in E:
    fs[j].add((x,a,b))
    if j:
     assert not (E-live)&nonflat
     assert all(k!=0 or y[0]!=1 for y,k in E-live)
assert list(map(len,fs))==[6]*5
assert not fs[0]&(fs[1]|fs[2]|fs[3]|fs[4]) and not fs[4]&(fs[1]|fs[2]|fs[3])
assert len(fs[1]&fs[2])==len(fs[1]&fs[3])==1 and not fs[2]&fs[3]
def sup(a,d):
 n=12000; result=F(0)
 for j in range(n):
  x=F(a-d)+F(2*d*j,n);y=x+F(2*d,n)
  cc=(x*x+a*a-d*d)**2/(4*a*a*y*y)
  v=1-cc+(4*cc-1)/(8*x)
  result=max(result,v)
 return result
vc=sup(4,2);vl=sup(5,1);vw=F(1,16)
assert vc<F('.3245') and vl<F('.1142')
def expu(x,m=20):
 assert 0<=x<1
 return sum(x**j/factorial(j) for j in range(m))+x**m/factorial(m)/(1-x/(m+1))
def phi(c):
 # Original conditional Pf factor compared at q_i=I for each fixed other q.
 K=F('.0123')+2*c*c/(1-2*F('.0583'))
 l=4*(2*K)/(1-2*K)
 return expu(2*l)
m_g=4*(vc*phi(F('.0545'))+2*vl*phi(F('.044')))
m_5=4*vw*phi(F('.0054'))
print('actual Wilson--Pf RMS D_g and D_5 bounds',float(m_g),float(m_5))
sg=sqrt_bounds(m_g)[1];s5=sqrt_bounds(m_5)[1]
# e1 -> g chronological Schur, then 5; incorporate its level-specific cross terms.
A=F('.04');K=F('.0581');bA=F('.15');tA=F('.11');bG=F('.00984');tG=F('.00979')
c=F('.000485');d=F('.000470');a5=F('.0011');g5=F('.0055')
h=2/(1-2*A)
Kg=K+d*c*h
Bg=bG+bA*h*c;Tg=tG+d*h*tA
u_g=Bg*Tg/(1-2*Kg)*sg
Kg5=g5+d*h*a5;K5g=g5+a5*h*c
B5=F('.00684')+bA*h*a5;T5=F('.0053')+a5*h*tA;K5=F('.0123')+a5*a5*h
hg=2/(1-2*Kg)
B5+=Bg*hg*Kg5;T5+=K5g*hg*Tg;K5+=K5g*hg*Kg5
u_5=B5*T5/(1-2*K5)*s5
u=u_g+u_5
# Existing e1 and joint H=(g,5) anchor reference: Wilson split EXACT, only Pf cross.
cs=F('.00121')
assert c*c+a5*a5<cs*cs and d*d+a5*a5<cs*cs
j=4*cs*cs/((1-2*A)*(1-2*F('.0583'))); b=6*j/(1-j); B=1/(1-2*b)
# u is L² under the TRUE z0 target. Use least sqrt(B) or its reciprocal
# explicitly with u (conservative multiply u by B before using unified formula).
print('RMS source drifts',float(u_g),float(u_5),float(u),'bounded log cross',float(b))
T=Z*B
def tr(x,err):
 return max(F(0),sqrt_bounds(x[0])[0]-err*B)**2/T,(sqrt_bounds(x[1])[1]+err*B)**2*T
p=tr(P,F(1415,1000)*u);v=tr(V,u);n=tr((Q[0]-N0**2,Q[1]),u)
lo=(1-odd*odd)*p[0]+v[0]-n[1];hi=p[1]+v[1]-n[0]
print('native observed whole SU2^5 G4',float(lo),float(hi))
assert F('-3.254e-6')<lo<hi<F('-9.11e-8')
