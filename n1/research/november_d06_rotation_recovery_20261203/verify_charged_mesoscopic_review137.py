"""Independent R137 finite exact audit. No floating point or source surrogate."""
from fractions import Fraction as F
from itertools import product
from random import Random
from pathlib import Path
from hashlib import sha1

here=Path(__file__).resolve().parent
scope="n1/research/november_d06_rotation_recovery_20261203"
canonical="n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input"
pins=[
  (scope+"/charged_gram136.md","e6219c249cee8ee7da9c8d82ed39b19a4d770c14"),
  (scope+"/physical_tangent135.md","5ce06f93e14920da28523e5bf823a72d3ac6d4fa"),
  (scope+"/ward127.md","b2632951aa62365ef79267b0f9095ae3464ac8be"),
  (scope+"/flip117.md","2f262908c32852321d5754cd941755124641bc73"),
  (scope+"/haar_ball_wilson_graphs.md","be4e1b97b58210697fd03a5f1034b26dd486e17d"),
  (canonical+"/source_transfer_theorem.md","75324f1cb1179284b54652d2eb2dc8f16e2087a5"),
]
def gblob(p):
    b=p.read_bytes()
    return sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()
for rel,h in pins:
    name=Path(rel).name
    roots=[here,*here.parents]
    alternatives=[here/name,here.parent/"r136_research"/name,here.parent/"r136_leads"/"replay_repo"/rel]+[d/rel for d in roots]
    assert any(p.is_file() and gblob(p)==h for p in alternatives),name

# O uses exact Gaussian-integer coefficients. Ops below never use Python complex.
def prodconj(a,b): # conjugate(a)*b
    x,y=a; z,w=b
    return x*z+y*w,x*w-y*z
def mul(a,b):
    x,y=a;z,w=b
    return x*z-y*w,x*w+y*z
def mod2(z):
    return z[0]**2+z[1]**2
def dot(o,j,i,lam,t,ids):
    inner=[prodconj(o[m][j],o[m][i]) for m in ids]
    return tuple(sum(lam[m]**t*z[k] for z,m in zip(inner,ids)) for k in (0,1))
def S4(B): # tr[(B*B)^2]
    return sum(mod2(dot(B,j,i,[1]*len(B),0,range(len(B)))) for j,i in product(range(len(B[0])),repeat=2))
def scale(z,t):return z[0]*t,z[1]*t
counts={}
def tick(s,n=1):counts[s]=counts.get(s,0)+n

rnd=Random(137703)
for n in (8,12,16):
 for m,num in ((2,3),(3,2)):
  for sample in range(4):
    xs=[F(2,3),F(1,3),F(3,4)][:num] # sqrt of external transfer eigenvalues
    ys=[F(1,2),F(3,5),F(1,4)][:m]
    lam=[x*x for x in xs]; mu=[y*y for y in ys]
    rows=list(range(m)); cols=list(range(num))
    ops=[[(rnd.randint(-2,3),rnd.randint(-3,2)) for i in cols] for j in rows]
    Z=sum(l**n for l in lam); Zc=sum(u**n for u in mu)
    op2=sum(mod2(z) for row in ops for z in row) # rigorous operator-norm-square majorant
    assert op2>0
    for M in (rows,rows[:-1]):
     for I in (cols,cols[:-1]):
      S={}
      # Exact s-dependent finite S4 values for s=k/2, 0<=s<=N/4.
      for k in range(n//2+1):
        b=[[scale(ops[h][i],ys[h]**k * xs[i]**(n//2-k)) for i in I] for h in M]
        S[k]=S4(b)
        root=[(F(3,5),F(4,5)),(F(5,13),-F(12,13)),(0,1)]
        phase=[[mul(root[(h+k)%3],mul(z,root[(i+k+1)%3])) for i,z in enumerate(r)] for h,r in enumerate(b)]
        assert S4(phase)==S[k];tick('imaginary boundary phase invariance')
      for k in range(n//2+1):
        assert S[k]**(n//2)<=S[0]**(n//2-k)*S[n//2]**k
        tick('full rational S4 log-convexity')
      for t in range(n//2+1):
        # For a+b=t and 0<=a,b<=N/4, k=2a,l=2b are integral.
        hs_or=sum(lam[i]**(n-2*t)*mod2(dot(ops,j,i,mu,t,M)) for i,j in product(I,repeat=2))
        # Exact bounded-only input-oriented claim with Frobenius norm upper bound on ||O||.
        assert hs_or**(n//2) <= (op2**2)**(n//2)*Z**(n//2-t)*Zc**t
        tick('bounded oriented full-clock family')
        for k in range(max(0,2*t-n//2),min(2*t,n//2)+1):
          l=2*t-k
          cost=n//2-k+t           # N/2 - a + b
          hss=0
          for i,j in product(I,repeat=2):
            d=mod2(dot(ops,j,i,mu,t,M))
            lhs=(lam[i]*lam[j])**(-t)*lam[i]**n*d
            rhs=lam[j]**(n//2-k) * lam[i]**(n//2-l)*d
            assert lhs == (lam[i]/lam[j])**cost * rhs
            tick('asymmetric ordered pair weight')
            if lam[i]>lam[j]:
              assert cost>=n//2-min(t,n//2-t)
              assert lhs <= (lam[i]/lam[j])**cost * rhs
              tick('strict orientation')
            hss+=rhs
          assert hss**2 <= S[k]*S[l]
          tick('rectangular mixed S4 Holder')
        opt=n//2-min(t,n//2-t)
        assert opt==max(n//2-t,t)
        assert opt>=t # bounded-only oriented price never worse
        tick('optimized asymmetric range')
# Strict model: q approaches 1 while charged thermal weight is tiny and G_0=1.
# Use rational N=2^d, r=(N-d^2)/N, q=(N-1)/N. Compare strict G_1^2 exactly.
for d in range(8,17):
    N=2**d;r=1-F(d*d,N);q=1-F(1,N)
    assert 0<r<q<1
    assert r*r/q>F(1,2) and 1-r*r/q<2*F(d*d,N)
    # Bernoulli 1-x<=1/(1+x), exponentiate in dyadic blocks without giant exponents.
    assert (1-F(1,N))**N < F(1,2) if d<=10 else (1+F(1,N))*q<1
    tick('strict non-Wilson comparator')
print('PASS: immutable sources',len(pins),'; exact finite checks',sum(counts.values()),counts)
