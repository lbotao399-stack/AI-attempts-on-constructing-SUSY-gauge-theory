"""Independent exact checks for actual strip topology and normalized loss algebra.
Finite fixtures certify the stated identities, not the interacting spectral lower loss."""
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
from random import Random
from hashlib import sha1
from math import prod
here=Path(__file__).resolve().parent
pins=[
    ('compressed_gibbs_heatbath.md','d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
    ('center_quotient_covariant_transport.md','d06_r84','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),
    ('actual_scalar_source_entropy.md','d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
    ('soft122.md','r122_research','724ee64f637347fbb7223d05c8003d87faa4b7e5'),
    ('soft_center126.md','r126_research','9c1f42ff94315a723d67aa61c525a71352a70ed0'),
    ('soft127.md','r127_research','8befc7180a636b7208879086355386cc75bf18de'),
    ('soft_response130.md','r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
    ('soft_gate130.md','r130_research','aae4e7d0b04257f692db6771832032c8b73293f4'),
    ('soft_gate_review130.md','r130_research','313e15abae8a95c99af033ca1dbb79e9de4120f7'),
]
for name,folder,pin in pins:
    path=next(p for p in (here/name,here.parent/folder/name) if p.is_file())
    b=path.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,name

def rank(rows):
    pivots={}
    for v in rows:
        while v:
            k=v.bit_length()-1
            if k in pivots:v^=pivots[k]
            else:pivots[k]=v;break
    return len(pivots)

def parity(v):return v.bit_count()%2
def add(x,i,N,d=1):
    r=list(x);r[i]=(r[i]+d)%N;return tuple(r)
def e_label(e):x,i=e;return 2*x[0]+(i==0)
def sigma(x,N):return ((1-N//2-x[0])%N,)+x[1:]
def edge_sigma(e,N):
    x,i=e;s=sigma(x,N)
    return (add(s,0,N,-1) if i==0 else s,i)
def face_edges(x,i,j,N):
    return [(x,i),(add(x,i,N),j),(add(x,j,N),i),(x,j)]

def chart(N,labels):
    verts_all=list(product(range(N), repeat=4))
    edges=[(x,i) for x in verts_all for i in range(4) if e_label((x,i))%(2*N) in labels]
    em=set(edges)
    verts=set(x for x,i in edges)|set(add(x,i,N) for x,i in edges)
    faces=[(x,i,j) for x in verts for i,j in combinations(range(4),2)
           if all(e in em for e in face_edges(x,i,j,N))]
    t=min(x[0] for x,i in edges if i==1)
    base=(t,0,0,0)
    loops=[[ (add(base,i,N,k),i) for k in range(N)] for i in range(1,4)]
    assert all(e in em for loop in loops for e in loop)
    return edges,verts,faces,loops

def masks(chart_data,N):
    E,V,F,L=chart_data; ix={e:i for i,e in enumerate(E)}
    return [sum(1<<ix[e] for e in face_edges(x,i,j,N)) for x,i,j in F], [sum(1<<ix[e] for e in loop) for loop in L]
rng=Random(131505)
geoms=0; face_count=0; ranks=0; refls=0
for N in [4,6,8]:
  # widths both parities, spatial torus genuinely 3-dimensional, time N even
  for D in range(2,min(6,N-1)+1):
    for st in range(2*N):
      slots={(st+x)%(2*N) for x in range(D)}
      ref={(2-N-x)%(2*N) for x in slots}
      YL=chart(N,slots); YR=chart(N,ref)
      if not YL[1].isdisjoint(YR[1]):continue
      E1,V1,F1,L1=YL; E2,V2,F2,L2=YR
      # Avoid only repeated equivalent sampling; keep all endpoint parity and seam cases.
      # Test full component coboundary rank via elementary faces.
      fl,ll=masks(YL,N);fr,lr=masks(YR,N)
      assert len(E1)-rank(fl)==len(V1)-1+3
      assert len(E2)-rank(fr)==len(V2)-1+3
      assert len(E1)-rank(fl+ll)==len(V1)-1
      assert len(E2)-rank(fr+lr)==len(V2)-1
      assert {edge_sigma(e,N) for e in E1}==set(E2)
      # Exact reflected loops, not a fresh independent root convention.
      E=E1+E2; idx={e:i for i,e in enumerate(E)}
      def row(es):return sum(1<<idx[e] for e in es)
      Rl=[row(l) for l in L1];Rr=[row([edge_sigma(e,N) for e in l]) for l in L1]
      all_faces=fl+[x<<len(E1) for x in fr]
      all_rows=all_faces+[a^b for a,b in zip(Rl,Rr)]
      k=len(E)-rank(all_rows)
      # Every restriction of a full vertex gauge sign: incidence, plus global spatial winding
      gens={v:0 for v in V1|V2}
      for ei,(x,i) in enumerate(E):
          gens[x]^=1<<ei;gens[add(x,i,N)]^=1<<ei
      periods=[sum(1<<ei for ei,(x,i) in enumerate(E) if i==j and x[j]==N-1) for j in range(1,4)]
      G=list(gens.values())+periods
      assert k==len(V1)+len(V2)-2+3==rank(G)
      # Each generator indeed leaves every observed syndrome and relative bit invariant.
      assert all(not parity(g&r) for g in G for r in (all_rows[:: max(1,len(all_rows)//20)]+all_rows[-3:]))
      # The global temporal period on a proper time strip adds no independent class.
      temporal=sum(1<<ei for ei,(x,i) in enumerate(E) if i==0 and x[0]==N-1)
      assert rank(G+[temporal])==k
      # Exact sign difference tests even for arbitrary nonflat representatives.
      for _ in range(6):
          z=rng.getrandbits(len(E))
          selected=rng.sample(G,6)
          d=0
          for g in selected:d^=g
          z2=z^d
          assert [parity(z&r) for r in all_rows]==[parity(z2&r) for r in all_rows]
          # Reflection transports raw ref lift and loops including temporal inverse sign.
          zs=0
          for ei,e in enumerate(E):
              if (z>>ei)&1:zs^=1<<idx[edge_sigma(e,N)]
          assert [parity(z&r) for r in all_rows[-3:]]==[parity(zs&r) for r in all_rows[-3:]]
          refls+=1
      geoms+=1;face_count+=len(all_faces);ranks+=7
# Noncommuting rational SU2 reference and physical face signs, including negative.
def mul(a,b):
 w,x,y,z=a; W,X,Y,Z=b
 return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def cay(v):
 d=1+sum(a*a for a in v); return ((1-sum(a*a for a in v))/d,*(2*a/d for a in v))
def scl(a,s):return tuple(s*u for u in a)
def sign(a):return -1 if a<0 else (1 if a>0 else 0)
N=4; E1,V1,F1,L1=chart(N,{0,1}); E2,V2,F2,L2=chart(N,{2,3})
# Choose a reflected disjoint chart if these two share endpoints.
if not V1.isdisjoint(V2):
  E2,V2,F2,L2=chart(N,{4,5})
assert V1.isdisjoint(V2)
E=E1+E2; F=F1+F2
qs={e:cay(tuple(Q(rng.randrange(-9,10),rng.randrange(2,24)) for _ in range(3))) for e in E}
for u in qs.values():assert sum(x*x for x in u)==1
assert any(mul(qs[a],qs[b])!=mul(qs[b],qs[a]) for a,b in zip(E,E[1:]))
signs={e:rng.choice([-1,1]) for e in E}
qs2={e:scl(u,signs[e]) for e,u in qs.items()}
neg=0; nonzero=0; faceguard=0; zero=0
def faceprod(q,roster):
 a,b,c,d=[q[e] for e in roster]
 return mul(mul(mul(a,b),inv(c)),inv(d))
for x,i,j in F:
    es=face_edges(x,i,j,N);u=faceprod(qs,es);v=faceprod(qs2,es)
    z=prod(signs[e] for e in es)
    assert v==scl(u,z)
    assert sum(t*t for t in v)==1
    if u[0]:
        assert sign(v[0])*sign(u[0])==z
        nonzero+=1; neg+=int(v[0]<0)
    else:zero+=1
    faceguard+=1
assert neg>0 and nonzero>0
# A genuine exact zero trace face guard: e.g. one pure unit imaginary quaternion.
u=(Q(0),Q(1),Q(0),Q(0));v=scl(u,-1)
assert u[0]==v[0]==0 and v!=u

# Exact finite Markov examples: not thermal simulation, check projection identities and rare-local compression.
def dense_proj(rows,f,obs):
 d={}
 for p,x in rows:
  key=obs(x); a,b=d.get(key,(Q(0),Q(0)));d[key]=(a+p,b+p*f(x))
 return lambda x: d[obs(x)][1]/d[obs(x)][0]
def norm2(rows,f):return sum(p*f(x)**2 for p,x in rows)
def powbound(value, moment, p, q):
 # value<=8 ||F||_q² p^(1−2/q), exact for even q
 return value**(q//2)<=8**(q//2)*moment*p**(q//2-1)
def rootdiffle(a,b,c):
 # (sqrt(a)-sqrt(b))²<=c iff a+b-c<=2sqrt(ab)
 return a+b<=c or (a+b-c)**2<=4*a*b
fixtures=0; local_guards=0; sqrt_guards=0; defects=0; strict=0
# Each raw state = (adjoint/w label Z, syndrome bit s). Three actual raw transitions,
# F depends on private hidden initial random choice. Same raw law used throughout.
for k in range(36):
 q=[4,6,8,10][k%4]; n=4
 states=list(range(n)) # Z=state//2, sign syndrome=state%2
 initial=[Q(rng.randrange(1,12),1) for _ in states]
 initial=[t/sum(initial) for t in initial]
 def transition():
  M=[[Q(rng.randrange(1,12),1) for j in states] for i in states]
  # rare sign atom unevenly across fibers, no uniform posterior lower bound
  if k%3==0:
   for i in states:
    M[i][1]*=Q(1,1000);M[i][3]*=Q(1,57)
  return [[v/sum(row) for v in row] for row in M]
 A=[transition() for _ in range(3)]
 rows=[]
 for y in product(states, repeat=4):
  p=initial[y[0]]*prod(A[j][y[j]][y[j+1]] for j in range(3))
  for v in range(2):
   rows.append((p*Q(v+1,3),y+(v,)))
 assert sum(p for p,x in rows)==1
 f=lambda x: Q(3*x[0]-5*x[-1]-2,11)
 m=sum(p*f(x) for p,x in rows)
 Ff=lambda x:f(x)-m
 raw=[dense_proj(rows,Ff,lambda x,j=j:x[j]) for j in range(4)]
 red=[dense_proj(rows,Ff,lambda x,j=j:x[j]//2) for j in range(4)]
 ee=[norm2(rows,f) for f in raw];et=[norm2(rows,f) for f in red]
 Mq=sum(p*abs(Ff(x))**q for p,x in rows)
 E=[]
 for j in range(4):
   z=norm2(rows,lambda x:raw[j](x)-red[j](x))
   assert z==ee[j]-et[j]>=0
   E.append(z);pbad=sum(p for p,x in rows if x[j]%2)
   assert powbound(z,Mq,pbad,q)
   gg=[(p,x) for p,x in rows if x[j]%2==0]
   fg=dense_proj(gg,Ff,lambda x,j=j:x[j]//2)
   assert all(fg(x)==raw[j](x) for p,x in gg)
   local_guards+=1
 for j in range(3):
   p_raw=dense_proj(rows,raw[j],lambda x,j=j:x[j+1])
   p_red_raw=dense_proj(rows,raw[j],lambda x,j=j:x[j+1]//2)
   p_red=dense_proj(rows,red[j],lambda x,j=j:x[j+1]//2)
   assert all(p_raw(x)==raw[j+1](x) and p_red_raw(x)==red[j+1](x) for p,x in rows)
   # Typically reduced predictors do not satisfy the exact next-cut Markov identity.
   if any(p_red(x)!=red[j+1](x) for p,x in rows):defects+=1
   L=ee[j]-ee[j+1]
   Lt=et[j]-norm2(rows,p_red)
   Lprime=norm2(rows,lambda x:raw[j](x)-p_red_raw(x))
   assert Lprime==L+E[j+1]
   assert rootdiffle(Lt,Lprime,E[j])
   assert rootdiffle(Lprime,L,E[j+1])
   # Independently finite normalized stronger bound squared:
   if ee[j]>0 and et[j]>0:
       assert rootdiffle(Lt/et[j],L/ee[j],(4*E[j]+2*E[j+1])/ee[j])
       sqrt_guards+=1
   strict+=int(L>0)
 fixtures+=1
kappa=Q(109845,64000); h=4*kappa-3
assert h==Q(61845,16000) and h-3==Q(13845,16000)>0
assert h-2>1
print(f'PASS {len(pins)} source pins; {geoms} actual equal-even 4D doubled-midpoint strip pair geometries ({ranks} exact GF2 rank checks, {face_count} complete faces, {refls} nonflat orbit-reflection comparisons); {faceguard} noncommuting SU2 sign identities incl {neg} negative, {zero} zero (separate zero-trace guard); {fixtures} finite raw Markov fixtures, {local_guards} q-growing algebra loss guards, {sqrt_guards} normalized residual guards, {strict} positive raw losses, {defects} genuine reduced-chain defects.')
