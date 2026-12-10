"""Actual finite doubled-midpoint cubical geometry and exact source-channel checks."""
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from hashlib import sha1
from random import Random
from collections import defaultdict
here=Path(__file__).resolve().parent
pins={
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
'center_quotient_covariant_transport.md':('d06_r84','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),
'soft122.md':('r122_research','724ee64f637347fbb7223d05c8003d87faa4b7e5'),
'soft_center126.md':('r126_research','9c1f42ff94315a723d67aa61c525a71352a70ed0'),
'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
'soft_response130.md':('r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
'soft_gate130.md':('r130_research','aae4e7d0b04257f692db6771832032c8b73293f4'),
'soft_gate_review130.md':('r130_research','313e15abae8a95c99af033ca1dbb79e9de4120f7')}
for n,(folder,h) in pins.items():
 p=next(p for p in [here/n,here.parent/folder/n] if p.is_file());b=p.read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n
rng=Random(13100)
def rank(rows):
 P={}
 for r in rows:
  while r:
   k=r.bit_length()-1
   if k in P:r^=P[k]
   else:P[k]=r;break
 return len(P)
def parity(x):return x.bit_count()&1
geom=relations=defect_cases=reflection=0
for N,D in [(6,2),(6,3),(6,4),(8,2),(8,3),(8,4),(8,5),(8,6),(10,7)]:
 M=2*N
 allv=list(product(range(N),repeat=4));dirs=range(4);tau=3
 def at(x,i):return tuple((v+int(i==k))%N for k,v in enumerate(x))
 def sig(x):return x[:3]+((1-N//2-x[3])%N,)
 def se(e):
  x,i=e
  return (sig(at(x,i)),i) if i==tau else (sig(x),i)
 def edges(labels):
  return [(x,i) for x in allv for i in dirs if (2*x[3]+int(i==tau))%M in labels]
 def verts(es):return {v for x,i in es for v in (x,at(x,i))}
 # at most 4 different parity/start cases each; relative reflected strips must be vertex disjoint.
 cases=0; seen=set()
 for start in range(M):
  a={(start+j)%M for j in range(D)}
  b={(2-N-z)%M for z in a}
  ea,eb=edges(a),edges(b);va,vb=verts(ea),verts(eb)
  if va&vb:continue
  par=(start%2,(start+D-1)%2,int(start+D>M))
  if par in seen:continue
  seen.add(par);cases+=1
  es=ea+eb; ep={e:k for k,e in enumerate(es)}
  assert len(ep)==len(es) and {se(e) for e in ea}==set(eb)
  rows=[]; face_sets=[]
  for x in allv:
   for i,j in combinations(dirs,2):
    f=((x,i),(at(x,i),j),(at(x,j),i),(x,j))
    if all(e in ep for e in f):
     face_sets.append(f)
     rows.append(sum(1<<ep[e] for e in f))
  assert len(set(rows))==len(rows)
  assert rank(rows)==len(es)-(len(va)+len(vb)-2+6) # one T³ in each connected component
  hor=next(z//2 for z in a if z%2==0)
  loops=[]
  for d in range(3):
   loop=[]
   for v in range(N):
    x=tuple(v if k==d else (hor if k==tau else 0) for k in dirs)
    loop.append((x,d))
   assert all(e in ep for e in loop)
   l=sum(1<<ep[e] for e in loop)
   r=sum(1<<ep[se(e)] for e in loop)
   loops.append(l^r)
  # Full fiber kernel = arbitrary vertex signs (+ three common spatial periods).
  assert rank(rows+loops)==len(es)-(len(va)+len(vb)-2+3)
  # Show actual global-flat sign edits span exactly the correct dimension.
  cobmap=defaultdict(int)
  for x,i in es:
   bit=1<<ep[x,i];cobmap[x]^=bit;cobmap[at(x,i)]^=bit
  cob=list(cobmap.values())
  periods=[sum(1<<ep[e] for e in es if e[1]==d and e[0][d]==N-1) for d in range(3)]
  basis=cob+periods
  assert rank(basis)==len(va)+len(vb)-2+3
  for p in periods:
   assert all(not parity(p&f) for f in rows+loops)
  for k in range(24):
   # Arbitrary nonflat sign history, edited by one true global cochain.
   signs=rng.getrandbits(len(es))
   potentials={v:rng.randrange(2) for v in va|vb};w=[rng.randrange(2) for _ in range(3)]
   change=0
   for x,i in es:
    bit=potentials[x]^potentials[at(x,i)]^(w[i] if i<3 and x[i]==N-1 else 0)
    if bit:change|=1<<ep[x,i]
   edit=signs^change
   assert all(parity(signs&r)==parity(edit&r) for r in rows+loops)
   if any(parity(signs&r) for r in rows):defect_cases+=1
   refl=sum(((signs>>ep[e])&1)<<ep[se(e)] for e in es)
   assert all(parity(signs&r)==parity(refl&r) for r in loops)
   reflection+=1;relations+=len(rows)+3
   # flipping a single cochain coordinate can create local face defect
  geom+=1
  if cases>=3:break
assert defect_cases>0
# Exact positive rational probability fixtures on a raw chain. Labels x encode
# two adjoint-history values (swap under sigma), sigma swaps defect syndromes,
# and w (relative winding) is invariant. Small p bounds use actual local syndrome.
states=list(product(range(2),range(2),range(3))) # x,w,s=0 good or asymmetric negative s=1/2
def reflect(t):return (1-t[0],t[1],0 if t[2]==0 else 3-t[2])
sgn=lambda t:1 if t[0]==1 else -1
red=lambda t:t[:2]
def normalize(v):
 s=sum(v);assert s>0
 return [x/s for x in v]
def dotmass(p,v):return sum(a*b for a,b in zip(p,v))
def group_predict(p,v,keys):
 m=defaultdict(F);n=defaultdict(F)
 for a,b,k in zip(p,v,keys):m[k]+=a;n[k]+=a*b
 return [n[k]/m[k] if m[k] else F(0) for k in keys]
def rootdiffle(a,b,c): # |sqrt(a)-sqrt(b)|²<=c
 assert min(a,b,c)>=0
 t=a+b-c
 return t<=0 or t*t<=4*a*b
fixtures=errors=nonmarkov=winding=0
for it in range(60):
 # choose all transition kernels positive, respecting sigma; give rare syndromes tiny prior weight.
 eps=F(1,10**(2+it%5))
 weights={s:F(rng.randrange(1,10))*(1 if s[2]==0 else eps) for s in states if s[0]==0}
 weights.update({reflect(s):weights[s] for s in states if s[0]==0})
 p=normalize([weights[s] for s in states])
 v=[F(sgn(s)*(1+2*s[1]+int(s[2]!=0))) for s in states] # actual odd source hidden before first read
 assert dotmass(p,v)==0
 # initial source read equals raw first state (can insert a noisy hidden first step).
 e0=dotmass(p,[x*x for x in v])
 q8=dotmass(p,[x**8 for x in v])
 prevL=[]
 for t in range(5):
  keys=list(map(red,states))
  u=group_predict(p,v,keys)
  err=dotmass(p,[(a-b)**2 for a,b in zip(v,u)])
  e=dotmass(p,[a*a for a in v]);et=dotmass(p,[a*a for a in u])
  assert e-et==err
  pb=sum(a for a,s in zip(p,states) if s[2]!=0)
  assert err**4<=8**4*q8*pb**3 # actual local event cost q=8
  assert all(x==0 for x in group_predict(p,v,[s[1] for s in states]));winding+=1
  if t==4:break
  # Gaussian-free, generic sigma-symmetric true transitions. For a reflected
  # row generate by reflected columns (each row denominator identical on reflected counterpart).
  trans={}
  for s in states:
   if s[0]:continue
   raw=[F(rng.randrange(1,15))*(1 if t0[2]==0 else eps) for t0 in states]
   row=normalize(raw);trans[s]=row
   trans[reflect(s)]=[row[states.index(reflect(t0))] for t0 in states]
  joint=[[p[a]*trans[s][b] for b in range(len(states))] for a,s in enumerate(states)]
  p2=[sum(row[b] for row in joint) for b in range(len(states))]
  v2=[sum(joint[a][b]*v[a] for a in range(len(states)))/p2[b] for b in range(len(states))]
  u2=group_predict(p2,v2,keys);er2=dotmass(p2,[(a-b)**2 for a,b in zip(v2,u2)])
  e2=dotmass(p2,[a*a for a in v2]);et2=dotmass(p2,[a*a for a in u2]);L=e-e2
  # Direct reduced adjacent channel applied to actual source predictor u,
  # not to a falsely propagated new Markov state.
  u2pred=[sum(joint[a][b]*u[a] for a in range(len(states)))/p2[b] for b in range(len(states))]
  u2pred=group_predict(p2,u2pred,keys)
  Lt=et-dotmass(p2,[a*a for a in u2pred]);assert L>=0 and Lt>=0
  assert rootdiffle(L,Lt,2*(err+er2))
  if et:
   assert rootdiffle(L/e,Lt/et,4*(err+er2)/e)
  if u2pred!=u2: nonmarkov+=1
  errors+=1;p,v=p2,v2
 fixtures+=1
assert nonmarkov>0
k=F(109845,64000);h=4*k-3
assert h==F(61845,16000) and h-3==F(13845,16000)>0
print(f'PASS {len(pins)} pinned original inputs; {geom} actual equal-even four-torus strip geometries (exact GF2 ranks/global-flat extension); {relations} arbitrary ungated cochain invariance checks, {defect_cases} nonflat histories, {reflection} exact reflected winding tests; {fixtures} exact positive source chains, {errors} raw/reduced same-law normalized residual bounds ({nonmarkov} actual non-Markov projection defects), {winding} zero winding-only predictors.')
