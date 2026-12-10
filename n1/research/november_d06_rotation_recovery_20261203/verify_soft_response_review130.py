"""Independent exact finite diagnostics for R130 actual source-facing strips.

Tests two independent complete-factor supports on a doubled clock including
arbitrary subsets of short windows; a separate binary finite-range Gibbs
probability tests conditional normalization, hidden-vs-observed redraws,
unpaired hard gates, and selected/observed mass. The binary model is not a
Wilson action or a bound on the physical source covariance.
"""
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path
from itertools import product, combinations
from collections import defaultdict
from random import Random

HERE=Path(__file__).resolve().parent
PINS={
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
'soft_overlap_crossreview127.md':('r127_research','a6479e6130330aaf3042ef60c235efa9e580819b'),
'soft_residual129.md':('r129_research','9d4a1e644a99172f09ed3ad5409f061b3d03c0c6'),
'soft_residual_review129.md':('r129_research','16b22108b7d6e197ff56b4c8d89399f65dfd270e'),
'slice_form129.md':('r129_research','9aac4b2aeffd623a8d4f6cee8255ec06244d7d37'),
'soft_response130.md':('r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
}
for name,(folder,pin) in PINS.items():
    paths=(HERE/name,HERE.parent/folder/name)
    assert any(p.exists() and (lambda b: sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin)(p.read_bytes()) for p in paths),name

# Real midpoint slots: three spatial directions at even labels, one temporal
# direction at odd labels. Validate reflected storage/time signs independently.
def ring_slots(N,H,D,u):
    M=2*N; l=1-N+2*u; r=1-2*u
    span=lambda a,b:set(t%M for t in range(a,b+1))
    B=span(l+2*H-D+1,l+2*H)|span(r-2*H,r-2*H+D-1)
    C=span(l-2*H,l-2*H+D-1)|span(r+2*H-D+1,r+2*H)
    Y=span(l-2*H,l+2*H)|span(r-2*H,r+2*H)
    I=span(l+2*H+1,r-2*H-1)
    O=set(range(M))-Y-I
    Z=Y-B-C
    I_C=span(l-2*H+D,r+2*H-D)
    O_C=set(range(M))-I_C-C
    return B,C,Y,I,O,Z,I_C,O_C
rng=Random(20261210); nc=ng=nr=0
for N,H in ((160,2),(192,3),(256,4),(384,5),(640,7),(1024,10)):
    M=2*N; stride=5*H+5
    for u in (stride,2*stride):
        for D in range(2,H+1):
            B,C,Y,I,O,Z,IC,OC=ring_slots(N,H,D,u)
            Bnext=ring_slots(N,H,D,u-stride)[0]
            assert len(B)==2*D and len(C)==2*D
            assert Bnext<=OC and B<=IC and I<=IC
            assert B.isdisjoint(C) and Z.isdisjoint(B|C)
            # Verify all possible pairs of labels in a complete interval of D+1;
            # any factor or many-link subset containing one offending pair fails.
            for a in range(M):
                for offset in range(D+1):
                    b=(a+offset)%M
                    pair={a,b}
                    assert not (pair&I and pair&O)
                    assert not (pair&IC and pair&OC)
                    assert not (pair&I and pair&(set(range(M))-I-B))
                    assert not (pair&O and pair&(Y-C))
                    nc+=1
            # Test finite read windows of random discontiguous supports (including
            # zeros, repeated slots and wrap intervals) not just nearest pairs.
            for _ in range(60):
                l=rng.randrange(M); d=rng.randrange(D+1)
                slots={(l+i)%M for i in range(d+1) if rng.randrange(2)}
                if slots&I: assert slots&Y<=B
                if slots&O: assert slots&Y<=C
                ng+=1
            R=lambda t:(2-N-t)%M
            assert {R(t) for t in B}==B and {R(t) for t in C}==C and {R(t) for t in Z}==Z
            for t in range(N):
                a=1-N//2-t
                # reflection of t->t+1 becomes (a-1)->a in positive storage;
                # signed original AP transitions and local frame conjugations.
                x=t; y=(t+1)%N
                rs=lambda z:(-1)**((1-N//2-z)//N)
                st=(-1)**((t+1)//N)
                refst=(-1)**(((a-1)%N+1)//N)
                assert (2*((a-1)%N)+1)%M==R(2*t+1)
                assert (2*(a%N))%M==R(2*t)
                assert rs(x)*rs(y)*st==refst
                nr+=1

# Complex source tested as two separate exact real quadratures (real, imag).
# Tuple coordinates: observed mass m, x (inner), B (source-facing), z (dead),
# C (outer-facing), Y (next B). Each packet consists of two reflected arms.
pairs=list(product((0,1), repeat=2)); support_checks=identities=losses=strict=0
nontrivial_dead=0

def stat(rows,key,value):
    z=defaultdict(int); v=defaultdict(F)
    for s,w in rows:
        k=key(s); z[k]+=w; v[k]+=w*value(s)
    return z,{k:v[k]/w for k,w in z.items() if w}

def sqavg(rows,project,truth):
    Z=sum(w for _,w in rows); _,mean=stat(rows,project,truth)
    return sum(w*(truth(s)-mean[project(s)])**2 for s,w in rows)/Z

for seed in range(9):
  rng=Random(7100+seed)
  # Separate observed mass weights (not mixed centering); symmetric actual arm
  # factors, random positive couplings and a hard gate depending on B,z,C.
  inner=[[[rng.randrange(1,8) for _ in range(2)] for b in range(2)] for m in (0,1)]
  tr=[[[rng.randrange(1,8) for _ in range(2)] for a in range(2)] for m in (0,1)]
  tri=[[[[rng.randrange(1,6) for _ in range(2)] for c in range(2)] for z in range(2)] for m in (0,1)]
  def weight(s):
    m,x,b,z,c,y=s; w=(m+1)*(3 if x[0]==x[1] else 1)*(4 if y[0]==y[1] else 1)
    for i in (0,1):
      if c[i] and z[i]!=b[i]: return 0
      w*=inner[m][b[i]][x[i]]*tri[m][z[i]][c[i]][b[i]]*tr[m][c[i]][y[i]]
    return w
  def swapb(s): m,x,b,z,c,y=s; return m,x,b[::-1],z,c,y
  def swapz(s): m,x,b,z,c,y=s; return m,x,b,z[::-1],c,y
  def reflect(s): m,*v=s; return (m,*(p[::-1] for p in v))
  rows=[(s,weight(s)) for s in product((0,1),pairs,pairs,pairs,pairs,pairs)]
  rows=[(s,w) for s,w in rows if w]
  assert all(w==weight(reflect(s)) for s,w in rows)
  Z=sum(w for _,w in rows)
  B=lambda s:(s[0],s[2]); C=lambda s:(s[0],s[4]); Y=lambda s:(s[0],s[5])
  A=lambda s:(s[0],s[2],s[4])
  thick=lambda s:(s[0],s[2],s[3],s[4])
  good=lambda s:s[4]==(0,0) # all hidden histories permit either B orientation
  orb=lambda p:min(p,p[::-1])
  P=lambda s:(s[0],orb(s[2]) if good(s) else s[2],s[4],good(s))
  O=lambda s:(P(s),s[1],s[3],s[5]) # preserves hidden field, reveals extra coupling
  marg,_=stat(rows,A,lambda s:0)
  # Inert orbit midpoint swap often takes place on actual support; no score risk
  # even with nontrivial density difference. Genuine good event c=00 absorbs gate.
  nontrivial_dead+=sum(good(s) and s[3]!=s[3][::-1] and weight(swapz(s))!=w for s,w in rows)
  for quad in (0,1):
    raw=lambda s:s[1][0]-s[1][1] if quad==0 else (s[1][0]-s[1][1])*(2+s[0])
    _,cent=stat(rows,lambda s:s[0],raw)
    assert all(v==0 for v in cent.values())
    # Distinct source-facing, full thick and next cut conditional expectations.
    _,f=stat(rows,B,raw); _,g=stat(rows,C,raw); _,h=stat(rows,Y,raw)
    _,fthick=stat(rows,thick,raw)
    for s,w in rows:
      assert f[B(s)]==fthick[thick(s)]
      assert f[B(reflect(s))]==-f[B(s)]
      assert g[C(reflect(s))]==-g[C(s)]
      if good(s):
        assert weight(swapb(s))>0 and weight(swapz(s))>0
        assert raw(swapb(s))==raw(s) and f[B(swapz(s))]==f[B(s)]
        support_checks+=1
    fval=lambda s:f[B(s)]; gval=lambda s:g[C(s)]; hval=lambda s:h[Y(s)]
    _,gf=stat(rows,C,fval); _,hg=stat(rows,Y,gval)
    assert gf==g and hg==h
    e=sum(w*fval(s)**2 for s,w in rows)/Z
    eg=sum(w*gval(s)**2 for s,w in rows)/Z
    eh=sum(w*hval(s)**2 for s,w in rows)/Z
    assert e-eh==sqavg(rows,C,fval)+sqavg(rows,Y,gval)
    # Hidden and observed posterior comparison; exact actual marginal odds.
    beta=defaultdict(F); ratio=defaultdict(F); conn=defaultdict(F)
    worst=F(1)
    for s,w in rows:
      if not good(s): continue
      lam=F(weight(swapb(s)),w)
      worst=max(worst,lam,1/lam)
      a=A(s)
      ratio[a]+=w*lam
      conn[a]+=w*(raw(s)-fval(s))*lam
    r={a:ratio[a]/marg[a] for a in ratio}
    c={a:conn[a]/marg[a] for a in conn}
    for a in r:
      m,b,Cv=a; at=(m,b[::-1],Cv)
      assert r[a]==F(marg[at],marg[a])
      assert r[a]*r[at]==1
      assert f[m,b[::-1]]-f[m,b]==c[a]/r[a]
      assert c[at]==-c[a]/r[a]**2
      identities+=1
    vp=sqavg(rows,P,fval); vo=sqavg(rows,O,fval)
    _,op=stat(rows,O,fval); _,pp=stat(rows,P,fval)
    gain=sum(w*(op[O(s)]-pp[P(s)])**2 for s,w in rows)/Z
    right=sum(marg[a]*c[a]**2/(2*r[a]*(1+r[a])) for a in r)/Z
    cheap=sum(marg[a]*c[a]**2/(4*worst**2) for a in r)/Z
    assert e-eh>=e-eg>=vp==vo+gain==right>=cheap>=0
    strict+=gain>0
    losses+=1
    # Independent differentiation of the complete unnormalized hidden sum under
    # formal linear source perturbation; F fixed under T by construction.
    for a in r:
      ww=sum(w for s,w in rows if A(s)==a)
      dww=sum(w*raw(s) for s,w in rows if A(s)==a)
      nt=sum(weight(swapb(s)) for s,w in rows if A(s)==a)
      dnt=sum(weight(swapb(s))*raw(s) for s,w in rows if A(s)==a)
      assert F(dnt*ww-nt*dww,ww*ww)==c[a]
      identities+=1
assert strict>0 and nontrivial_dead>0
print(f"PASS {len(PINS)} exact frozen pins; {nc} cyclic support-pair guards, {ng} arbitrary short local windows, {nr} actual doubled AP midpoint/sign cases; {support_checks} observed-good support/inert/active checks, {identities} rational marginal derivative and reciprocal likelihood identities, {losses} posterior variance decompositions, {strict} strict hidden-to-marginal gains; {nontrivial_dead} inert edits with genuine density changes.")
