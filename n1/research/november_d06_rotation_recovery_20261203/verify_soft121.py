"""Exact finite checks. Root-of-unity clock identities use F_1009; positive tests use Q.
No Wilson mixing experiment and no floating-point extrapolation."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from functools import lru_cache

P=1009
primitive=next(g for g in range(2,P) if all(pow(g,(P-1)//r,P)!=1 for r in (2,3,7)))
def inv(a): return pow(a%P,-1,P)
def xval(z): return (2-z-inv(z))%P
def sym(v): return (v+inv(v))*inv(2)%P
def stencil(a,b,c,r): return (a-(1+r)*b+r*c)%P
def dft(a,w): return sum(v*pow(w,t,P) for t,v in enumerate(a))%P
counts=Counter()

for N,b in ((112,2),(144,3),(168,3),(252,4),(336,6),(504,7)):
    B=N//b
    root=pow(primitive,(P-1)//N,P)
    obs=[(t*t*t+7*t+31)%97 for t in range(N)]
    mean=sum(obs)*inv(N)%P
    obs=[(a-mean)%P for a in obs]
    # Arbitrary real periodic mark, with randomised clock origin; genuine cyclic covariance.
    C=[sum(obs[t]*obs[(t+d)%N] for t in range(N))*inv(N)%P for d in range(N)]
    tri=[sum(x+y==s for x in range(b) for y in range(b))*inv(b)%P for s in range(2*b-1)]
    Y=[sum(hu*hv*C[(j*b+v-u)%N] for u,hu in enumerate(tri) for v,hv in enumerate(tri))
       *inv(b)%P for j in range(B)]
    ch=[dft(C,pow(root,i,P)) for i in range(N)]
    for n in range(1, B//16+1):
      for mult in (1,2,4):
        a=n*mult
        w=pow(root,a,P)
        y=xval(pow(w,b,P)); x=xval(w)
        A=[]; alias=[]
        for ell in range(b):
            j=(a+ell*B)%N; z=pow(root,j,P)
            wt=sum(pow(z,t,P) for t in range(b))*sum(pow(inv(z),t,P) for t in range(b))*inv(b*b)%P
            assert wt==y*inv(b*b*xval(z))%P
            A.append(wt)
            alias.append((x*inv(xval(z)))**2*ch[j]%P)
            counts["true fine alias weights"]+=1
        direct=dft(Y,pow(w,b,P))
        assert sum(A)%P==1
        assert direct==sum(A[ell]**2*ch[a+ell*B] for ell in range(b))%P
        assert direct*inv(A[0]**2)%P==sum(alias)%P
        counts["complete triangular covariance identities"]+=1
      w0=pow(root,b*n,P)
      nodes=[xval(pow(w0,j,P)) for j in (1,2,4)]
      rho=(nodes[1]-nodes[0])*inv(nodes[2]-nodes[1])%P
      kern=[stencil(*[sym(pow(w0,i*d,P)) for i in (1,2,4)],rho) for d in range(B)]
      assert kern[0]==kern[1]==kern[-1]==0
      assert sum(kern)%P==0
      for q in (2*inv(3)%P,3*inv(7)%P,7*inv(9)%P):
        Q=pow(q,b,P); s=(1-Q)**2*inv(Q)%P
        if any((s+y)%P==0 for y in nodes): continue
        # The only used box covariances are at genuine distinct fine pairs.
        c=[(pow(q,t,P)+pow(q,N-t,P))%P for t in range(N)]
        boxed=[sum(c[(d*b+v-u)%N] for u in range(b) for v in range(b))*inv(b)%P for d in range(B)]
        boxed[0],boxed[1],boxed[-1]=456,787,855  # arbitrary contacts (including fictive asymmetric values)
        factor=(sum(pow(q,t,P) for t in range(b))*sum(pow(inv(q),t,P) for t in range(b))*inv(b))%P
        assert factor==s*inv(b*(1-q)**2*inv(q))%P
        cN=(inv(Q)-Q)*(1-pow(q,N,P))%P
        y,z,t=nodes
        rhs=factor*cN*(z-y)*(t-y)*inv((s+y)*(s+z)*(s+t))%P
        assert sum(v*k for v,k in zip(boxed,kern))%P==rhs
        counts["full two-arc box and contact identities"]+=1

# Conditional independent interiors given interacting walls. The state space is finite;
# these fixtures independently test the conditional contact pattern even with correlated walls.
C=5
walls=list(product((-1,1), repeat=C)); interiors=walls
def cw(s): return 5+sum(a==s[(i+1)%C] for i,a in enumerate(s))
zw=sum(map(cw,walls))
for shape in ("box","triangle"):
  lag=[F(0) for _ in range(C)]; residual_total=[F(0) for _ in range(C)]
  for s in walls:
    ps=F(cw(s),zw)
    ep=[F(s[i]+2*s[(i+1)%C],5) for i in range(C)]
    def pred(u,j): # block with source dependence on each adjoining wall as well
       f=lambda i:(2+s[i])*u[i]+3*s[(i+1)%C]
       return f(j) if shape=="box" else f(j)+2*f((j+1)%C)
    z=[pred(ep,j) for j in range(C)]
    for t in interiors:
      pt=ps
      for i in range(C): pt*= (1+t[i]*ep[i])/2
      u=[pred(t,j)-z[j] for j in range(C)]
      for d in range(C):
        lag[d]+=pt*u[0]*u[d]
        residual_total[d]+=pt*(pred(t,0)*pred(t,d)-z[0]*z[d])
    counts["interacting wall configurations"]+=1
  assert lag==residual_total and lag[0]>0
  for d in range(C):
      if min(d,C-d)>(shape=="triangle"): assert lag[d]==0
  if shape=="triangle": assert lag[1]==lag[-1]>0

for qnum in (1,2,3,5):
 for qden in (7,11,13,17):
  q=F(qnum,qden)
  for b in (2,3,5,9,16):
   Q=q**b
   bare=sum(q**(r-t) for r in range(b) for t in range(b))/b
   assert bare==(1-Q)**2/Q/(b*(1-q)**2/q) and bare>=b
   for x in (F(1,100),F(1,9),F(1,4)):
    s=(1-Q)**2/Q; y=3*x; z=6*x; c=(1/Q-Q)*(1-Q**32)
    a,b1,d=[c/(s+j) for j in (x,y,z)]
    k=bare*(a-b1-(y-x)/(z-y)*(b1-d))
    assert k==bare*c*(y-x)*(z-x)/((s+x)*(s+y)*(s+z)) and k>0
    counts["positive rational thermal kernels"]+=1
print("PASS:",dict(counts))
