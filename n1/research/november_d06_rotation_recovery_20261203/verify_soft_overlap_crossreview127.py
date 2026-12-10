"""Independent verification of actual-collar arm structure / finite likelihood algebra.
The discrete fixture is not a simulation of the Wilson field law.
"""
from pathlib import Path
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha1
R=Path(__file__).resolve().parents[1]
pins={
 'r127_research/soft_review127.md':'93d0a0e46fec34f2e77c236c30bc1df4382a2c33',
 'r127_research/soft127.md':'8befc7180a636b7208879086355386cc75bf18de',
 'r126_research/soft_center126.md':'9c1f42ff94315a723d67aa61c525a71352a70ed0',
 'r126_research/soft_center_review126.md':'ef770ac75cd30436987ce7f7ab1c2b38d7b49751',
 'd06_r78/compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43'}
for file,h in pins.items():
 p=Path(__file__).resolve().parent/Path(file).name
 if not p.exists():p=R/file
 b=p.read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h

# Actual midpoint-time geometric collar rosters for complete held-link partitions:
# each time label on the doubled-time circle is a full spatial slice (even)
# or a layer of stored temporal links (odd).  Distinct held components have
# no overlapping incident vertex layers. All local windows of the admitted
# diameter belong to one of four free arms or one held collar, never mixture.
geom=0; windows=0
for N,H in [(64,1),(96,2),(132,3),(180,4),(224,5),(360,7),(512,12)]:
  step=5*H+5
  for u in [step,2*step]:
    v=u-step
    # paired l_j=1/2-N/2+u_j, r_j=1/2-u_j in doubled units
    centers=[(1-N+2*u)%(2*N),(1-2*u)%(2*N),
             (1-N+2*v)%(2*N),(1-2*v)%(2*N)]
    def dist(a,b):
      return min((a-b)%(2*N),(b-a)%(2*N))
    held=[{t for t in range(2*N) if dist(t,c)<=2*H} for c in centers]
    if any(dist(a,b)<=4*H+2 for i,a in enumerate(centers) for b in centers[i+1:]):
      continue
    U=set.union(*held); free=set(range(2*N))-U
    def comps(s):
      s=set(s); out=[]
      while s:
        t=s.pop(); walk=[t]; c={t}
        while walk:
          for p in ((walk[0]+1)%(2*N),(walk[0]-1)%(2*N)):
            if p in s:s.remove(p);walk.append(p);c.add(p)
          walk=walk[1:]
        out.append(c)
      return out
    regions=comps(free)
    assert len(regions)==4
    # reflection sigma sends t->2-N-t in doubled units even and odd layers,
    # odd labels automatically encode temporal edge reversal re-storing.
    refl=lambda t:(2-N-t)%(2*N)
    assert {refl(t) for t in held[0]}==held[1]
    assert {refl(t) for t in held[2]}==held[3]
    vertex=lambda h:{w%(2*N) for t in h for w in ([t] if t%2==0 else [t-1,t+1])}
    for i,h in enumerate(held):
      for k in held[i+1:]:assert not vertex(h)&vertex(k)
    neighbors=[{i for i,h in enumerate(held) if bool(h & {(x+e)%(2*N) for x in c for e in (-1,1)})} for c in regions]
    assert all(len(s)==2 for s in neighbors)
    # All adjacent windows up to the permitted interaction diameter tested,
    # including those crossing the periodic seam and temporal whiskers.
    for start in range(2*N):
      for s in range(2*H+1):
        V={(start+i)%(2*N) for i in range(s+1)}
        touches=[j for j,c in enumerate(regions) if c&V]
        assert len(touches)<=1
        if not touches: assert sum(bool(h&V) for h in held)<=1
        else:
          j=touches[0]
          assert all(not h&V for i,h in enumerate(held) if i not in neighbors[j])
        windows+=1
    geom+=1

# Finite gate fixture. Label = (adjoint observable a, hidden lift t).
# Genuine local 9-site cyclic arm integration with two internal inner nodes,
# one outer node and one internal node in each corridor. Mirrored corridor
# potentials are not symmetric as functions of their inner/outer arguments.
states=list(product(range(2),repeat=2))
pairs=list(product(states,repeat=2))
a=lambda x:x[0]
h=lambda x:x[1]
flip=lambda x:(a(x),1-h(x))
swap=lambda xs:xs[::-1]
obs=lambda X:(a(X[0]),a(X[1]),h(X[0])^h(X[1]))
xI=lambda x,n: 1+3*a(x)+2*a(n)+2*(h(x)==h(n))
between=lambda n,m: 2+4*(a(n)==a(m))+(h(n)==h(m))
xO=lambda y,n: 1+2*a(y)+a(n)+3*(h(y)==h(n))
kLeft=lambda x,n: 1+4*a(x)+a(n)+2*(h(x)==h(n))
kRight=lambda n,y: 2+a(n)+3*a(y)+(h(n)==h(y))
fixtures=0;strict=0;crosszero=0;emptystrata=0;numstates=0
for flag in range(3):
 def allowed(x,y):
  if flag==0:return True
  if flag==1:return h(x)==h(y)
  return (a(x),a(y))!=(1,1) or h(x)==h(y)
 def W(X,Y,interior):
  x1,x2=X;y1,y2=Y
  n,m,o,s,t=interior
  g=allowed(x1,s) and allowed(s,y1) and allowed(x2,t) and allowed(t,y2)
  return (xI(x1,n)*between(n,m)*xI(x2,m)*xO(y1,o)*xO(y2,o)*
          kLeft(x1,s)*kRight(s,y1)*kLeft(x2,t)*kRight(t,y2)*g)
 def inn(X):
  wt=lambda n,m:xI(X[0],n)*between(n,m)*xI(X[1],m)
  z=sum(wt(n,m) for n,m in product(states,repeat=2))
  return z,Q(sum(wt(n,m)*(a(n)-a(m)) for n,m in product(states,repeat=2)),z)
 def out(Y):return sum(xO(Y[0],o)*xO(Y[1],o) for o in states)
 def arm(x,y):return sum(kLeft(x,n)*kRight(n,y)*allowed(x,n)*allowed(n,y) for n in states)
 allint=list(product(states,repeat=5));D={};S={}
 for X,Y in product(pairs,repeat=2):
   val=sum(W(X,Y,inter) for inter in allint)
   v,s=inn(X);assert val==v*out(Y)*arm(X[0],Y[0])*arm(X[1],Y[1])
   score=sum(W(X,Y,inter)*(a(inter[0])-a(inter[1])) for inter in allint)
   assert score==val*s
   D[X,Y]=val;S[X]=s
 for X,Y in D:
   assert D[X,Y]==D[swap(X),swap(Y)]
   assert D[X,Y]==D[tuple(map(flip,X)),tuple(map(flip,Y))]
   assert S[X]==-S[swap(X)]==S[tuple(map(flip,X))]
   if D[X,Y] and not D[X,swap(Y)]:crosszero+=1
 for wi,wo in product(range(2),repeat=2):
  p={(X,Y):Q(D[X,Y]) for X,Y in D if obs(X)[2]==wi and obs(Y)[2]==wo}
  norm=sum(p.values())
  if not norm:
   emptystrata+=1;continue
  p={q:w/norm for q,w in p.items()}
  zero=Q(0);gden=defaultdict(Q);gnum=defaultdict(Q);zbar=defaultdict(Q);zdelta=defaultdict(Q);zsq=defaultdict(Q);src={}
  for X,Y in p:
   gden[Y]+=p[X,Y];gnum[Y]+=p[X,Y]*S[X]
   straight=p[X,Y];crossed=p[X,swap(Y)];mix=(straight+crossed)/2
   if mix:
    b=(straight-crossed)/(straight+crossed)
    obsXY=obs(X),obs(Y)
    zbar[obsXY]+=mix;zdelta[obsXY]+=mix*b;zsq[obsXY]+=mix*b*b
    if obsXY in src:assert src[obsXY]==S[X]
    src[obsXY]=S[X]
   numstates+=1
  g={Y:(gnum[Y]/gden[Y] if gden[Y] else zero) for Y in pairs if Y in gden}
  for Y in g:
   assert gden[Y]==gden[swap(Y)]
   assert g[Y]==-g[swap(Y)]==g[tuple(map(flip,Y))]
  e=sum(p[X,Y]*S[X]**2 for X,Y in p)
  ep=sum(g[Y]**2*gden[Y] for Y in g)
  bf=sum(src[c]**2*(m-zsq[c]) for c,m in zbar.items())
  br=sum(src[c]**2*(m-zdelta[c]**2/m) for c,m in zbar.items())
  var=sum(src[c]**2*(zsq[c]-zdelta[c]**2/m) for c,m in zbar.items())
  assert 0<=bf<=br<=e-ep
  assert br-bf==var>=0
  strict+=int(var>0)
  # The contrast computed after projection from marked and re-paired marginals
  # is exactly the conditional mean and remains odd under output exchange.
  for c,m in zbar.items():
    xx,yy=c;crossc=(xx,(yy[1],yy[0],yy[2]))
    assert zbar[crossc]==m and zdelta[crossc]==-zdelta[c]
  fixtures+=1
assert strict>0 and crosszero>0 and emptystrata>0
print('PASS',len(pins),'immutable pins;',geom,'actual paired midpoint/whisker geometries,',windows,'complete local time windows;',numstates,'normalized finite arm/collar states;',fixtures,'positive strata,',emptystrata,'zero sectors,',crosszero,'forbidden crosses;',strict,'strict source-weighted hidden-lift Jensen gains.')
