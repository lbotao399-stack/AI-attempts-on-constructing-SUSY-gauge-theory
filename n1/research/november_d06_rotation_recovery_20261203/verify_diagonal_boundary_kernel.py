from fractions import Fraction as F
from itertools import product

n_geom=n_odds=n_minor=n_invol=0
# Diagonal torus geometry; dirs 1,2 move depth by +/-1, 3,4 preserve.
for N in (8,10,12,14):
  def sign(d):
    d%=N
    return 0 if d in (0,N//2) else (1 if d<N//2 else -1)
  def bd(d): return min(d%N,(-d)%N,(d-N//2)%N,(N//2-d)%N)
  steps=(1,-1,0,0)
  for d,i in product(range(N),range(4)):
    a,b=sign(d),sign(d+steps[i])
    assert a*b!=-1
    assert sign(-d)==-a
    assert sign(-d-steps[i])==-b
    n_geom+=1
  for d,i,j in product(range(N),range(4),range(4)):
    if i>=j:continue
    depths=[d,d+steps[i],d+steps[j],d+steps[i]+steps[j]]
    signs={sign(x) for x in depths}
    if -1 in signs and 1 in signs:
      assert all(bd(x)<=2 for x in depths)
    n_geom+=1
for wuv,w00,wu0,w0v,wrv,wr0 in product(range(1,5),repeat=6):
    K=F(wuv*w00,wu0*w0v); KR=F(wrv*w00,wr0*w0v)
    assert K/KR==F(wuv*wr0,wu0*wrv)
    n_odds+=1
# Conditional strip minorization relative to true marginals, unequal bases.
for a,b,c,d in product(range(1,5),repeat=4):
  K=((a,b),(c,d)); lo=min(a,b,c,d); hi=max(a,b,c,d)
  for p,q in product((F(1,4),F(1,2),F(3,4)),repeat=2):
    u=(p,1-p);v=(q,1-q)
    Z=sum(u[i]*v[j]*K[i][j] for i,j in product(range(2),repeat=2))
    w=[[u[i]*v[j]*K[i][j]/Z for j in range(2)] for i in range(2)]
    m=[sum(w[i]) for i in range(2)];n=[sum(w[i][j] for i in range(2)) for j in range(2)]
    rho=F(lo*lo,hi*hi)
    res=[[w[i][j]-rho*m[i]*n[j] for j in range(2)] for i in range(2)]
    assert all(z>=0 for row in res for z in row)
    assert all(sum(res[i])==(1-rho)*m[i] for i in range(2))
    assert all(sum(res[i][j] for i in range(2))==(1-rho)*n[j] for j in range(2))
    n_minor+=1
# Boundary labels b=0,1 exchanged by theta, each has two strip states.
for a,b,c,d in product(range(1,5),repeat=4):
  M=((a,b),(c,d)); tot=2*sum(sum(row) for row in M)
  W=[[F(0) for _ in range(4)] for _ in range(4)]
  for i,j in product(range(2),repeat=2):
    W[i][2+j]=W[2+j][i]=F(M[i][j],tot)
  nu=[sum(row) for row in W]
  J=[[W[i][j]/nu[i] for j in range(4)] for i in range(4)]
  def app(g):return [sum(J[i][j]*g[j] for j in range(4)) for i in range(4)]
  def meanB(g):
    return [sum(nu[j]*g[j] for j in range(2*(i//2),2*(i//2)+2))/sum(nu[j] for j in range(2*(i//2),2*(i//2)+2)) for i in range(4)]
  def dot(g,h):return sum(nu[i]*g[i]*h[i] for i in range(4))
  anti=[1,1,-1,-1]
  assert app(anti)==[-z for z in anti]
  for g in product(range(-1,2),repeat=4):
    PB=meanB(g); rest=[g[i]-PB[i] for i in range(4)]
    assert meanB(app(g))==app(PB)
    assert dot(PB,app(rest))==0 and dot(rest,app(PB))==0
    ev=[(PB[i]+app(PB)[i])/2 for i in range(4)]
    od=[(PB[i]-app(PB)[i])/2 for i in range(4)]
    assert dot(g,app(g))==dot(ev,ev)-dot(od,od)+dot(rest,app(rest))
    n_invol+=1
print('PASS',n_geom,n_odds,n_minor,n_invol,'geometry/odds/minorization/involution checks')
