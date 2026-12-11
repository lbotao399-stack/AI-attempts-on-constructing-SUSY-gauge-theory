#!/usr/bin/env python3
"""Independent exact finite controls for shell replacement, not a Wilson estimator."""
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from itertools import product
import hashlib

H=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203/'
pins={
 'near_angular_window.md': ('42dd68ec970da91dcce4d638c9515416465b43cd','d06-near-angular'),
 'compressed_gibbs_heatbath.md':('69cec95f49d52927e6a12e564e7cd27e2de68d43','d06_r78'),
 'sparse_orbit_localization.md':('b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a','d06_r86'),
 'observation_hessian133.md':('3d25529a605e121e014d93266f109938d5c48ca5','r133_research'),
 'collective134.md':('97ad7d945335f44be0571344c4142ff9559f9e96','r134_research'),
 'clip_entropy134.md':('910b34a068585baa255d1135b4571d86ac7204f4','r134_research'),
 'sparse_terminal135.md':('9839b6a8d1469d64927c4678125933349a8eb0ac','r135_research'),
}
def git(p):
 b=p.read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for nm,(blob,folder) in pins.items():
 opts=[H/nm, H.parent/folder/nm, H.parent/'r137_leads/replay_repo'/scope/nm]
 assert any(p.is_file() and git(p)==blob for p in opts),(nm,blob)

# Exact stationary noncommuting 3-state hidden chain, reversible individually
# (symmetric uniform-stationary transitions). Strictly positive. Observations
# eta I + (1-eta) Pi of each distinct separator. No analogy to Wilson assumed.
c=Counter()
Z=range(3);one=F(1);zero=F(0)
eye=tuple(tuple(F(i==j) for j in Z) for i in Z)
unif=tuple(tuple(F(1,3) for j in Z) for i in Z)
def plus(v,w):return tuple(x+y for x,y in zip(v,w))
def scale(a,v):return tuple(a*x for x in v)
def sub(v,w):return plus(v,scale(-1,w))
def mat(a,b):return tuple(tuple(sum(a[i][k]*b[k][j] for k in Z) for j in Z) for i in Z)
def act(a,v):return tuple(sum(a[i][j]*v[j] for j in Z) for i in Z)
def dot(v,w):return sum(x*y for x,y in zip(v,w))/3
def perm(p):return tuple(tuple(F(p[i]==j) for j in Z) for i in Z)
def mix(a,b,t):return tuple(tuple(t*x+(1-t)*y for x,y in zip(r,s)) for r,s in zip(a,b))
def norm(v):return max(map(abs,v))
def pred(steps,a,b):
 m=eye
 for k in range(a,b): m=mat(m,steps[k])
 return m
def expectation(steps,i,f,out,Y):
 # Y reads two exterior variables X_out,X_(out+1), may be nonproduct.
 h=tuple(sum(steps[out][a][b]*Y[a][b] for b in Z) for a in Z)
 return dot(f,act(pred(steps,i,out),h))
perms=[(1,0,2),(0,2,1),(2,1,0)]
for k in [2,3,4,5]:
  steps=[mix(mix(eye,perm(perms[i%3]),F(2,5)),unif,F(i%3+2,i%3+4))
         for i in range(2*k+2)]
  assert mat(steps[0],steps[1]) != mat(steps[1],steps[0]);c['noncommuting transitions']+=1
  for f0 in [(F(2),F(-1),F(-1)),(F(-3,2),F(1,2),F(1))]:
   for lo,hi in [(F(1,3),F(15,16)),(F(1,2),F(1)),(F(1,5),F(19,20))]:
    fl=[f0];d=[];hirows=[]
    for j in range(k):
     # Uniform-stationary symmetric transition averaged twice through S.
     g=act(steps[j],fl[-1])
     # Verify each K*K via explicit two-stage Bayes, not dichotomized outputs.
     for eta in [lo,hi]:
      Q=mix(eye,unif,eta)
      post=tuple(sum(F(1,3)*Q[i][o]*g[i] for i in Z)/sum(F(1,3)*Q[i][o] for i in Z) for o in Z)
      actual=act(Q,post)
      assert actual==scale(eta**2,g)
      c['literal posterior backprojection']+=3
     hirows.append(scale(hi**2,g))
     fl.append(scale(lo**2,g))
     d.append(sub(hirows[-1],fl[-1]))
     assert sum(fl[-1])==sum(d[-1])==0
     assert dot(fl[-1],fl[-1])<=lo**4 *dot(fl[-2],fl[-2])
     c['iterated contraction']+=1
    out=2*k
    for seed in range(10):
     Y=tuple(tuple(F(((a+1)*(b+2)+seed*a*b+seed)%13-6,7)
                  for b in Z) for a in Z)
     ysup=max(abs(x) for r in Y for x in r)
     raw=expectation(steps,0,f0,out,Y)
     retained=sum(expectation(steps,j+1,d[j],out,Y) for j in range(k))
     errs=[]
     for j in range(k):
      v=expectation(steps,j,fl[j],out,Y)-expectation(steps,j+1,hirows[j],out,Y)
      assert abs(v)<=(1-hi**2)*norm(fl[j])*ysup
      if hi==1:assert v==0
      errs.append(v);c['arbitrary exterior shielding']+=1
     rem=expectation(steps,k,fl[-1],out,Y)
     assert raw-retained==sum(errs)+rem
     assert abs(rem)<=lo**(2*k)*norm(f0)*ysup
     c['ordered telescoping']+=1
    # Bilateral replacement, F on disjoint inner and far shell stacks.
    # Symmetric individual transitions, reverse stack in descending index order.
    n=2*k+1;g0=(F(-1),F(1),F(0));gg=g0;d2=[]
    for ell in range(k):
      pos=n-ell;gn=act(steps[pos-1],gg)
      d2.append((pos-1,scale(hi**2-lo**2,gn)));gg=scale(lo**2,gn)
    G=dot(f0,act(pred(steps,0,n),g0))
    GG=sum(dot(d[j],act(pred(steps,j+1,pos),elem)) for j in range(k) for pos,elem in d2)
    E=lo**(2*k)+k*(1-hi**2)
    assert abs(G-GG)<=norm(f0)*norm(g0)*(1+2*k)*E
    c['double response error']+=1
# Countercontrol: raw S^c includes the interior. Perfect S observation does
# NOT make an interior variable independent of itself.
P=mix(eye,unif,F(1,2));f=(F(-1),F(0),F(1));g=act(P,f)
assert dot(f,f)-dot(g,g)>0
c['not arbitrary complement Y']+=1

# Radial shell inequalities checked in all 4 oriented links using exact
# cardinality formulas for max-coordinate shells; radii differ by <=1.
for k,R,w in product(range(1,11),range(1,5),range(12,30)):
 if w<=4*R+3:continue
 for j in range(1,k+1):
  r=4*j*w
  # Number of vertices with |dist-r|<=w+1, assuming r+w+2<N/4.
  n=(2*(r+w+1)+1)**4-(2*(r-w-2)+1)**4
  assert 4*n<=4*4*(2*(r+w+1)+1)**3*(4*w+6)
  assert 4*n<=10**6 * k**3 * w**4
  assert w-1-(3*R+1)-R>=w-4*R-2  # buffer to either boundary
  if j>1:assert 4*(j-1)*w+w+1<=r-w-2*R
  c['four-dimensional shell scales']+=1
# Exact check a^(-2) times pointwise fourth jet and near set total,
# and N^6 far budget in both example physical calendars.
for q in range(3,12):
 n=6**q
 for a in [F(1,n),F(1,6**(q//2))]:
  for L in range(1,11):
   assert 1/a**6<=n**6
   assert (2*L+1)**4*(a*L)**4/a**2<=81*a**2*L**8
   c['original physical angular prices']+=1

print(len(pins),'authentic source pins')
for name,num in sorted(c.items()):print(num,name)
