"""Exact deterministic locality replay for literal greedy/cut structure.
Toy dimensions/finite sample tests, not native strict or physical cap."""
from itertools import product,permutations
from random import Random
from pathlib import Path
R=Random(80247); P=Path(__file__).parent
for name, needles in {
'ActualOriginalRHSNormalizedWindowReadJan02.lean':['signedBallEquiv','signedDisplacementRead','actualOldRHSColorCompleteRead432','actualOldRHSMarkCompleteRead432','actualMasterColorSet'],
'ActualOriginalRHSCenterLocalityJan02.lean':['actualOldRHSAcceptColor432','actualOldRHSWidthAllowed432','masterRoster_filter_present','widthFoldLocal'],
'ActualOriginalRHSRectangleLocalityJan02.lean':['actualOldRHSRectCuts432','actualOldRHSCandidatePieces432','actualOldRHSRetainPiece432','rectSiteDiameter'],
'ActualOriginalRHSCrossOuterLocalityJan02.lean':['centerDeterminationRadius','repairDeterminationRadius','actualOldRHSLocalDecodedPhysicalReferenceEq432','actualCellMinUnique']}.items():
 s=(P/name).read_text()
 assert all(x in s for x in needles)
cases=0
# Greedy acceptance actual sorted colors, absent fixed colors no-op.
def dist(a,b,n): return min((a-b)%n,(b-a)%n)
def center(colors,master,H,n):
 A=set()
 for c in master:
  A|={x for x,k in enumerate(colors) if k==c and all(dist(x,y,n)>H for y in A)}
 return A
for _ in range(200):
 n=39; H=1; K=R.randrange(1,6); master=list(range(K+2))
 a=[R.randrange(K) for i in range(n)]
 x=R.randrange(n); radius=H*len(master)
 b=[v if dist(i,x,n)<=radius else R.randrange(K+2) for i,v in enumerate(a)]
 A=center(a,master,H,n); B=center(b,master,H,n)
 assert (x in A)==(x in B)
 assert A==center(a,sorted(set(a)),H,n)
 cases+=1
# Exact first feasible width with fixed earlier neighbor radius and all
# negative candidate endpoint comparisons. Sparse sites on long torus.
def widths(A,colors,master,H,C0,n):
 w={}
 for c in master:
  for x in sorted(A):
   if colors[x]!=c: continue
   for j in range(17):
    t=H+2*C0*(j+1)
    if all(dist((x+s*t)%n,(z+tt*w[z])%n,n)>=C0
           for z in A if colors[z]<c and dist(x,z,n)<=1000*H
           for s,tt in product([-1,1],repeat=2)):
     w[x]=t;break
   else:w[x]=H+2*C0
 return w
for _ in range(80):
 n=16001; H=1; C0=1; master=list(range(4)); x=0
 A=set(R.sample(range(n),40))|{x}
 col={k:R.randrange(4) for k in A}
 B=set(A); col2=col.copy()
 radius=1000*H*len(master)
 for k in list(B):
  if dist(x,k,n)>radius and R.randrange(2): B.remove(k); col2.pop(k)
 for k in R.sample(range(n),20):
  if dist(x,k,n)>radius:B.add(k);col2[k]=R.randrange(4)
 assert widths(A,col,master,H,C0,n)[x]==widths(B,col2,master,H,C0,n)[x]
 cases+=1
# Integer-sided torus rectangle source: exact stored sites, actual endpoint
# cuts of all intersecting parents, least rank at exact doubled midpoint.
n=53; H=1; W=4*H; R0=2
Rect=lambda lo,w:(tuple(lo),tuple(w))
def pts(P):
 lo,w=P
 return set(product(*[[(a+i)%n for i in range(b+1)] for a,b in zip(lo,w)]))
def inside2(P,t):
 lo,w=P; v=[(x-2*a)%(2*n) for x,a in zip(t,lo)]
 return all((u==0 if b==0 else 0<u<2*b) for u,b in zip(v,w))
def mid(P):
 lo,w=P;return tuple((2*a+b)%(2*n) for a,b in zip(lo,w))
def cop(P,Q):
 a,w=P;b,u=Q
 return [x>0 for x in w]==[x>0 for x in u] and all(a[i]==b[i] for i in range(2) if w[i]==0)
def pieces(P,parents):
 lo,w=P; A=pts(P); cuts=[]
 for i in range(2):
  C={0,w[i]}
  for Q in parents:
   if A&pts(Q):
    b,u=Q
    for h in [b[i],(b[i]+u[i])%n]:
     t=(h-lo[i])%n
     if t<=w[i]: C.add(t)
  c=sorted(C)
  cuts.append(list(zip(c,c[1:])) if w[i] else [(0,0)])
 return [Rect([(lo[i]+t[i][0])%n for i in range(2)],[y-x for x,y in t]) for t in product(*cuts)]
def rank(P,col):
 return tuple(sorted(col[x] for x in pts(P)))
def retain(parents,col):
 result=set()
 for P in parents:
  for B in pieces(P,parents):
   assert pts(B)<=pts(P)
   for Q in parents:
    if cop(P,Q) and inside2(Q,mid(B)):
     assert pts(P)&pts(Q)
   if all(rank(P,col)<=rank(Q,col) for Q in parents if cop(P,Q) and inside2(Q,mid(B))):
    result.add(B)
 return result
def ball(x,r):return {y for y in product(range(n),repeat=2) if max(dist(a,b,n) for a,b in zip(x,y))<=r}
x=(0,0); B=ball(x,R0); BN=ball(x,R0+W); BC=ball(x,R0+2*W)
for _ in range(120):
 allpts=list(product(range(n),repeat=2));col={p:i for i,p in enumerate(allpts)};col2=col.copy()
 near=[Rect(((R.randrange(-8,9))%n,(R.randrange(-8,9))%n),(R.randrange(5),R.randrange(5))) for i in range(20)]
 a=set(near)
 b=set(p for p in a if pts(p)&BN)
 for i in range(12):
  p=Rect((R.randrange(n),R.randrange(n)),(R.randrange(5),R.randrange(5)))
  if not pts(p)&BN: b.add(p)
 for p in allpts:
  if p not in BC:col2[p]+=n*n
 AA=retain(a,col);BB=retain(b,col2)
 assert {p for p in AA if pts(p)&B}=={p for p in BB if pts(p)&B}
 cases+=1
# Actual signed oriented action represented covariantly; normalized
# record equality implies mark ratio t, not t^-1. Test signed axis
# and inverse-coordinate relation for actual group of 384 rotations.
es=list(product([-1,1],repeat=4)); ps=list(permutations(range(4)))
def act(g,v):
 p,e=g;return tuple(e[i]*v[p[i]] for i in range(4))
def inv(g):
 p,e=g;q=tuple(p.index(j) for j in range(4))
 return q,tuple(e[q[i]] for i in range(4))
vs=[(1,2,3,4),(0,-1,5,-3)]
for g in product(ps,es):
 for v in vs:
  assert act(inv(g),act(g,v))==v
  assert max(map(abs,act(g,v)))==max(map(abs,v))
  cases+=1
# The actual tag-law query windows are centers, not their minimum
# priority. Inflate each by c before graph: if any cross-center pair
# is within c, at least one common site occurs in both support sets.
# At >3hr, color windows have no pair of points with displacement≤hr.
for _ in range(500):
 n=61; hr=3;c=3*hr
 A=set(R.sample(range(n),R.randrange(1,5)))
 B=set(R.sample(range(n),R.randrange(1,5)))
 inflate=lambda S,r:{y for y in range(n) if any(dist(x,y,n)<=r for x in S)}
 AA=inflate(A,c);BB=inflate(B,c)
 if AA.isdisjoint(BB):
  assert all(dist(x,y,n)>c for x,y in product(A,B))
 if all(dist(x,y,n)>c for x,y in product(A,B)):
  assert all(dist(u,v,n)>hr for u,v in product(inflate(A,hr),inflate(B,hr)))
 cases+=1
# Source-level binding of new safe deterministic center windows and
# identical complete read-law margin before both graphs.
s=(P/'ActualOriginalCorrectedDirectProvenanceJan02.lean').read_text()
assert 'actualSafeXiLinkCenters HF (actualMasterColorSet rF numberingF)' in s
assert 'actualSafeXiLinkCenters HC (actualMasterColorSet rC numberingC)' in s
assert 'actualRHSDecorateOwnerWithMargin RF RC C.forest C.gaugeStep.L (preRoleReads k)' in s
assert s.index('preRoleReads"')<s.index('read0"')<s.index('variable (c:ActualPhysicalComponent')
s=(P/'ActualOriginalRHSBranchTableWithMarginJan02.lean').read_text()
assert 'actualRHSDecorateOwnerWithMargin RF RC forest L rs' in s
print('PASS: exact finite deterministic center/width/cut/record source tests',cases)
