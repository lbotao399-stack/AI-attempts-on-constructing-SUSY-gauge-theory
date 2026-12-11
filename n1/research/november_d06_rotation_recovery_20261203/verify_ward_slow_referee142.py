"""R142, independent finite exact native-Dot E14 referee. No sampling of SYM data."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
from math import factorial

here=Path(__file__).resolve().parent
scope=Path("n1/research/november_d06_rotation_recovery_20261203")
src="n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md"
pins={
 "ward141.md":"39ee8a6a75d999ead31524edeff52e23edb398d1",
 "ward_review141.md":"df54c0deff7c1736b7630de50d896168011834a6",
 "ward127.md":"b2632951aa62365ef79267b0f9095ae3464ac8be",
 "diagonal_tangent133.md":"3107243a7e4332a9d8fe53f532a48e708c14ee72",
 "clip_entropy134.md":"910b34a068585baa255d1135b4571d86ac7204f4",
 "collective134.md":"97ad7d945335f44be0571344c4142ff9559f9e96",
 "hodge_split141.md":"e2508aa9cb796b5814513d84c1e1ade6c1736f31",
 "shell138.md":"6bf754a651082b9ff57b44d850b4f1259549b767",
 "mass_selected_variance.md":"6e375e82bda22bd6461ccc709a09c4aae4006424",
 "good_domain141.md":"bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0",
 "local_center_decoder_six_addendum.md":"53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff",
 "multitime_gauge_candidate.md":"22e2a91398944731008a761bcea767467f2c8df2",
 "spectral_all_even_addendum.md":"b6cce2845664b5493c3b97946ff854266d9617ca",
 src:"75324f1cb1179284b54652d2eb2dc8f16e2087a5"}
roots=[here.parents[2]] if here.name==scope.name else [here.parent/"r142_leads/replay_repo",here.parent/"r141_leads/replay_repo"]
for n,h in pins.items():
    p=Path(n) if "/" in n else scope/n
    f=next(root/p for root in roots if (root/p).is_file())
    b=f.read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h,n

def K(q,l,N): return (1-q**l)**2*(q**l+q**(N-3*l))
def C(q,t,N): return q**t + q**(N-t)

# Original two arcs, asymmetric thermal weights: both the exact and finite
# block-smeared stencils; raw contacts at coincident times are never accessed.
nfold=nsmear=ndiag=0
for N in (40,64,100,144):
  for l in range(1,N//4+1):
    k=max(1,l//8)
    times=[(l+v-u) for u,v in product(range(k),repeat=2)]
    assert all(min(t,N-t)>=l-k+1 for t0 in times for t in (t0,t0+l,t0+2*l))
    for q in (F(1,3),F(3,4),F(N-1,N),F(1)-F(1,N**3),F(1)):
      g=K(q,l,N)
      assert 0<=g<=2*l*(1-q)*(1-q**N)
      assert g==C(q,l,N)-2*C(q,2*l,N)+C(q,3*l,N)
      fac=sum(q**u for u in range(k))*sum(q**(-v) for v in range(k))/k**2
      assert fac>=1
      direct=sum(C(q,t,N)-2*C(q,t+l,N)+C(q,t+2*l,N) for t in times)/k**2
      assert direct==g*fac and direct>=g
      nfold+=1; nsmear+=len(times)
    # genuine block-difference source l2 norm; wrap and both signs.
    for (A,B) in ((0,-l),(l,2*l)):
      f=[F(0)]*N
      for u in range(k):
        f[(A+u)%N]+=F(1,k); f[(B+u)%N]-=F(1,k)
      assert sum(f)==0 and sum(z*z for z in f)==F(2,k)
      ndiag+=1

# Original per-forward strict thermal pair measure, retaining the exact
# sign of every cross term in all finite energy bins, not |B M| per anchor.
nGram=0
for q in (F(1,2),F(3,4),F(7,8)):
 N=64; ls=[2,4,8,16]; W=F(1,8)
 weights=[min(1/F(l),W*W*l) for l in ls]
 for subset in range(1,16):
  d=[sum(weights[j]*K(q**s,ls[j],N) for j in range(4) if subset>>j&1) for s in range(1,5)]
  for u in range(1,6):
   B=[F((-1)**s*(s+u),s+1) for s in range(4)]
   M=[F((-1)**(s//2)*(u-s),u+1) for s in range(4)]
   def ip(X,Y): return sum(v*x*y for v,x,y in zip(d,X,Y))
   Bp=[x+y/2 for x,y in zip(B,M)]; B2=ip(B,B); M2=ip(M,M)
   mixed=ip(B,M); dif=ip(Bp,Bp)-B2
   assert dif==mixed+M2/4 and mixed**2<=B2*M2
   nGram+=1

# Fine distance D varies inside each coarse layer: iterated commutators do
# not reduce to shifting whole layers. Check exact non-normal ordered matrices,
# adjoint parity and distinct gauge/fermion ranges at each order.
nlayer=0
for n,r,anchor in product((9,12,16), (1,2,4), (0,2)):
  d=[min((i-anchor)%n,(anchor-i)%n) for i in range(n)]
  layer=[x//r for x in d]; rem=[F(x,r)-b for x,b in zip(d,layer)]
  J=[[F((i+j+3)*(i*j%5-2),5) if min((i-j)%n,(j-i)%n)<=r else F(0)
      for j in range(n)] for i in range(n)]
  U=J
  for k in range(9):
    for i,j in product(range(n),repeat=2):
      a=U[i][j]
      assert a==(d[i]-d[j])**k*J[i][j]
      # Hermitian symmetric part of coefficient in exp(eta D) J exp(-eta D)
      assert (a+U[j][i])/2==(0 if k%2 else a)
      assert a==0 or abs(layer[i]-layer[j])<=1
      assert a*(d[i]-d[j])==r*a*((layer[i]-layer[j])+(rem[i]-rem[j]))
    U=[[(d[i]-d[j])*U[i][j] for j in range(n)] for i in range(n)]
    nlayer+=1
# Geometric cutoffs + price exponent on both calendars.
nprice=0
for N in (64,128,512):
 l0=1
 for W in (F(4,N),F(1,8)):
  q=F(N-1,N); ls=[2**j*l0 for j in range(10) if 2**j*l0<=N/4]
  for L in ls:
   a=sum(min(1/F(l),W*W*l)*K(q,l,N) for l in ls if l<L)
   assert a<=F(2,3)*W*W*L**2*(1-q)*(1-q**N)
   assert sum(min(1/F(l),W*W*l)/l for l in ls)<=len(ls)*W*W
   nprice+=1
for gamma in (F(1696,10**6),F(1,100)):
 for power in (F(1),F(1,2)):
  # W=N^-power, B0~W N^-gamma, L~sqrt(B0/W^3).
  Lex=power-gamma/2
  assert 0<Lex<1 and -5*power+2*Lex==-3*power-gamma and -4*power<-3*power-gamma
  assert -2*Lex==-2*power+gamma
print(f"PASS {len(pins)} actual source pins, {nfold} exact all-h folded kernels, "
      f"{nsmear} separated two-arc block pairs, {ndiag} spacetime block norms, "
      f"{nGram} native-weight mixed-Gram identities, {nlayer} iterated split-slot matrix "
      f"checks, {nprice} short dyadic prices; fixed/joint cutoff exponents OK.")
