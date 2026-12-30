**Convention:** the tabulated S2 normalization is 4 times conventional Wilson S_W; see final normalization correction and independent root audit. All conventional β ratios are four times table values.

# Literal AP adjoint-overlap Pfaffian vacuum polarization at flat links (Dec 27)

Research-only: one-loop finite bare lattice determinant, no full gauge integration or physical composite matching. Donor convention H=γ5(DW−1), overlap D=(1+γ5 sign H)/2 as used in literal deterministic KJ checker (same gamma frame). SU(2) generator iσ3/2 gives two complex adjoint charges ±1, with neutral unchanged. In a neighborhood of U=1 all-axis AP, D invertible, Pfaffian positive orientation fixed; log Pf=½Tr log D. For cosine mode charges ± produce equal quadratic coefficients, so net one charged spin sector.

## Exact mode formula
Use p∈(2π/N)(Z+½)^4, k∈(2π/N)Z⁴, k nonzero and 2k≠0 modulo 2π; links U_mu(x;t)=exp[t(iσ3/2)a_mu cos(k·(x+e_mu/2))]. Let H=H0+tB+t²C+..., m=3−Σ cos p, A=m+iγ·sin p, ω=(m²+Σ sin²p)^½≥1, H0=γ5 A, S=H0/ω, P_±=(1±S)/2, D0=(1+γ5S)/2. In charged + sector B_{p,p+sk}=γ5Σ a_mu[sin(p_mu+sk_mu/2)+iγ_mu cos(p_mu+sk_mu/2)]/2, s=±1. Adjoint block B† is exact. C_pp=γ5Σ a_mu²(cos p_mu−iγ_mu sin p_mu)/4. Charges − have opposite B, same C. C offdiagonal at ±2k not needed for logtrace. This seagull from Taylor expansion of both exponential hops must be retained.

Set Z_pq=2(P_+(p) B_pq P_−(q)+P_−(p) B_pq P_+(q))/(ωp+ωq). This is S1. On the diagonal p, let X=Σ_q Z_pq Z_qp and Y=Σ_q(B_pq Z_qp−Z_pq B_qp). Then S2_pp = sea + diag + off,
sea=(P+ C P−+P− C P+)/ω,
diag=−(P+ X P+−P− X P−)/2,
off=−(P+ Y P−−P− Y P+)/(2ω).
Derivation: S(t)^2=1 fixes same sign blocks; [H(t),S(t)]=0 fixes off-sign block uniquely. Gap ω≥1 and finite D inverse ensure Taylor expansion. Quadratic coefficient L2=[t²]logPf is exact
Σ_p tr[D0(p)^−1 γ5 S2_pp/2] − 1/8 Σ_pq tr[D0(p)^−1 γ5 Z_pq D0(q)^−1 γ5 Z_qp].
This is a Taylor coefficient, not the second derivative; Hessian is 2L2. Bare Wilson S2=V/4 (hat k² |a|²−(hat k·a)²), hat k_mu=2sin(k_mu/2). Longitudinal a=c hat k is exactly a periodic U(1) gauge orbit: choose G(x)=exp[−t c(iσ3/2)sin(k·x)] and G(x)G(x+e_mu)^−1 produces the link. Gauge invariance => L2=0 all N and all such k, stronger than finite checks. Gauge transformation preserves AP spin structure. Dense finite t independent real-space Wilson hop and full sign diagonalization validation below.

## Leading log coefficient at k=(0,0,0,2π/N)
Let r_N=−L2(e1)/(V hat k²/4). Then rigorous log coefficient r_N=log N/(6π²)+O(1), β-first bare finite Hessian. Subtract a=e4 longitudinal (zero), simplify p sum. At k=0 transverse-minus-longitudinal sum vanishes exactly by hypercubic symmetry; both ± branches make each p integrand even in k (seagull independent). Wilson sign H remains uniformly gapped for all p, so spin blocks S2_pp(k) are analytic with uniformly bounded k derivatives. D0^-1 has only p=0 singularity O(|p|^-1). Thus after subtracting its k=0 value and dividing by k², all S2 terms bounded by uniform summable O(|p|^-1). This includes seagull and diag/off, not omission.

For bubble D0^-1(p)=−2iγ·p/p²+O(1), D1_pq=iγ·a/4+O(|p|+|q|) near p=q=0, as exact gapped sign expansion. Derivative bounds for inverse expansion follow analytic numerator and denominator, leading homogeneous singular symbol degree −1. For |p|≥C|k| (fixed large C), difference between full bubble and leading homogeneous one, at k² coefficient, is O(|p|^-3) by product rule (one less singular factor or one extra momentum). Uniform bound on second k derivative along ±k shift; summation /V bounded. Taylor remainder of homogeneous leading term bounded O(k³ |p|^-5) (or even fourth), whose sum /V O(k²). Finite near shell |p|≤C|k| contains O_C(1) AP points, both p and p±k have norm≥c/N, each inverse O(N), so bubble and its k=0 counterpart O(N²); normalized sum O(N^-2)=O(k²). Away from small p all symbols smooth.

For continuum leading difference, after summing ± branches (reindex − branch by reflection) and spin trace, logPf density equals
−2[p1²−p4(p4+k)]/[p²(p+k e4)²].
Here each cos branch gives D1=iγ_a/4; two branches times −½ logtrace gives −tr(γp γa γq γa)/(4p²q²), and subtract e4. Expand around k=0, first odd terms integrate zero, k² coefficient is −2/p⁴ times angular
[(p1²−p4²)(4p4²/p⁴−1/p²)+2p4²/p²].
Average =−2[4(1/24−1/8)+1/2]=−1/3. On AP mesh, sum homogeneous degree −4 over Ck≤p≤δ equals radial integral plus O(1): per cell midpoint error ≤C(1/N)|p|^-5, normalized integral O(1); boundaries contribute O(1). Thus logPf density difference =−k²/(24π²)log N+O(k²). Divide by SW2/V=hat k²/4 to obtain stated coefficient. No four-dimensional interacting hierarchy, bare trajectory, or O-only physical source matching inferred.

## Actual finite results
Each L2 component order sea,diag,off,bubble; determinant action ratio negative log Pf / Wilson. N4 fundamental transverse L2=(7.88111417,−8.48437471,−2.32710047,4.28994862) sum 1.3595876132134066, ratio −.01062177822822974. N6 sum 2.7357326300349385, ratio −.008443619228502898. N8 sum 3.63353851901212, ratio −.006057459224129019. N12 sum 2.4165446838474054, ratio −.0017397121024072123. N16 sum −5.360405086175433, ratio +.0021490485594201315. N20 sum −21.40447271139783, ratio +.005466629848131944. N24 sum −46.918477608985995, ratio +.008300487646818013. All same fundamental longitudinal cancel to ≤3.64e−12 raw. Diagonal k=(1,1,0,0) transverse e1−e2 ratios N4 −.013230390362452006, N6 −.0141577264739888, N8 −.01212085796142601, N12 −.007606236866895749; partner longitudinal e1+e2 cancellation ≤1.14e−13 raw.

Independent dense 2³×4, one charged sector with real-space Wilson hopping and exact eigendecomposition at t=±.01,±.003,±.001: transverse Taylor L2=.04910395812978033; finite differences .04910899926713341, .049104412388108656, .049104007970868224. Longitudinal analytic −5.55e−17, finite-difference cancellation limited by roundoff. Mixed a=e1+e4 Taylor .04910395812978041, finite diff at .001 .049104006194511385. No mismatch from seagull or Majorana factor.

## Reproduction
The original N32 full-array attempt exceeded memory; use chunked code below (step 65536) instead. CPU bounded; all mode sums deterministic, no Monte Carlo or fit. Float errors from matrix arithmetic/cancellations, not interval certified.


```python
import numpy as np,itertools,sys
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1])
def tr(x):return np.trace(x,axis1=-2,axis2=-1)
def calc(N,kint,a,verbose=False):
 p=(np.array(list(itertools.product(range(N),repeat=4)))+.5)*2*np.pi/N
 k=np.array(kint)*2*np.pi/N; a=np.asarray(a)
 m=3-np.cos(p).sum(1); A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G)
 H=ch@A; w=np.sqrt(m*m+np.sum(np.sin(p)**2,1)); S=H/w[:,None,None]
 P=[(I+s*S)/2 for s in [1,-1]]
 D=(I+ch@S)/2; Di=np.linalg.inv(D)
 C=ch@((np.cos(p)@(a*a))[:,None,None]*I-1j*np.einsum('pa,a,aij->pij',np.sin(p),a*a,G))/4
 S1sq=np.zeros_like(H); comm=np.zeros_like(H); bubble=0j
 for s in [-1,1]:
  q=(np.array(list(itertools.product(range(N),repeat=4)))+s*np.array(kint))%N
  q=np.ravel_multi_index(q.T,(N,)*4)
  mid=p+s*k/2
  B=ch@((np.sin(mid)@a)[:,None,None]*I+1j*np.einsum('pa,a,aij->pij',np.cos(mid),a,G))/2
  # B maps p+s*k to p, midpoint sign unchanged
  Bdag=B.conj().swapaxes(-1,-2)
  den=(w+w[q])[:,None,None]
  Z=(P[0]@B@P[1][q]+P[1]@B@P[0][q])*2/den
  Zd=Z.conj().swapaxes(-1,-2)
  S1sq+=Z@Zd
  comm+=B@Zd-Z@Bdag
  bubble+=tr(Di@ch@Z@Di[q]@ch@Zd).sum()/4
 sea=(P[0]@C@P[1]+P[1]@C@P[0])/w[:,None,None]
 diag=-(P[0]@S1sq@P[0]-P[1]@S1sq@P[1])/2
 off=-(P[0]@comm@P[1]-P[1]@comm@P[0])/(2*w[:,None,None])
 # log Pf adjoint Majorana = 1/2 sum charges +/-; neutral absent, ± same coefficient.
 terms=np.array([tr(Di@ch@X).sum()/2 for X in [sea,diag,off]]+[-bubble/2])
 return terms

def chunk(N,kint,a,step=65536):
 k=np.array(kint)*2*np.pi/N;a=np.asarray(a);t=np.zeros(4,complex)
 def free(p):
  m=3-np.cos(p).sum(1);A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G);H=ch@A;w=np.sqrt(m*m+np.sum(np.sin(p)**2,1));S=H/w[:,None,None];P=[(I+s*S)/2 for s in [1,-1]];Di=np.linalg.inv((I+ch@S)/2)
  return w,P,Di
 for l in range(0,N**4,step):
  p=(np.array(np.unravel_index(np.arange(l,min(l+step,N**4)),(N,)*4)).T+.5)*2*np.pi/N
  w,P,Di=free(p)
  C=ch@((np.cos(p)@(a*a))[:,None,None]*I-1j*np.einsum('pa,a,aij->pij',np.sin(p),a*a,G))/4
  S1sq=np.zeros_like(C);comm=np.zeros_like(C);bubble=0j
  for s in [-1,1]:
   wq,Pq,Dq=free(p+s*k);mid=p+s*k/2
   B=ch@((np.sin(mid)@a)[:,None,None]*I+1j*np.einsum('pa,a,aij->pij',np.cos(mid),a,G))/2
   Bdag=B.conj().swapaxes(-1,-2)
   Z=(P[0]@B@Pq[1]+P[1]@B@Pq[0])*2/(w+wq)[:,None,None];Zd=Z.conj().swapaxes(-1,-2)
   S1sq+=Z@Zd;comm+=B@Zd-Z@Bdag;bubble+=tr(Di@ch@Z@Dq@ch@Zd).sum()/4
  sea=(P[0]@C@P[1]+P[1]@C@P[0])/w[:,None,None];diag=-(P[0]@S1sq@P[0]-P[1]@S1sq@P[1])/2;off=-(P[0]@comm@P[1]-P[1]@comm@P[0])/(2*w[:,None,None])
  t+=np.array([tr(Di@ch@X).sum()/2 for X in [sea,diag,off]]+[-bubble/2])
 return t
if __name__=='__main__':
 for N in [4,8,24,32,40]:
  k=(0,0,0,1);a=(1,0,0,0);t=chunk(N,k,a);norm=N**4*np.sin(np.pi/N)**2
  print(N,t,'sum',sum(t),'ratio',-sum(t).real/norm,'subtracted',-sum(t).real/norm-np.log(N)/(6*np.pi**2),flush=True)

```

Independent dense test:
```python
import numpy as np,itertools,sys
p=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex);e2=np.eye(2);z=np.zeros((2,2));I=np.eye(4);G=np.array([np.block([[z,-1j*s],[1j*s,z]])for s in p]+[np.block([[z,e2],[e2,z]])]);ch=np.diag([1,1,-1,-1])
def tr(x):return np.trace(x,axis1=-2,axis2=-1)
def calc(shape,kint,a,verbose=False):
 N=np.array(shape)
 p=(np.array(list(itertools.product(*(range(n)for n in N))))+.5)*2*np.pi/N
 k=np.array(kint)*2*np.pi/N; a=np.asarray(a)
 m=3-np.cos(p).sum(1); A=m[:,None,None]*I+1j*np.einsum('pa,aij->pij',np.sin(p),G)
 H=ch@A; w=np.sqrt(m*m+np.sum(np.sin(p)**2,1)); S=H/w[:,None,None]
 P=[(I+s*S)/2 for s in [1,-1]]
 D=(I+ch@S)/2; Di=np.linalg.inv(D)
 C=ch@((np.cos(p)@(a*a))[:,None,None]*I-1j*np.einsum('pa,a,aij->pij',np.sin(p),a*a,G))/4
 S1sq=np.zeros_like(H); comm=np.zeros_like(H); bubble=0j
 for s in [-1,1]:
  q=(np.array(list(itertools.product(*(range(n)for n in N))))+s*np.array(kint))%N
  q=np.ravel_multi_index(q.T,tuple(N))
  mid=p+s*k/2
  B=ch@((np.sin(mid)@a)[:,None,None]*I+1j*np.einsum('pa,a,aij->pij',np.cos(mid),a,G))/2
  # B maps p+s*k to p, midpoint sign unchanged
  Bdag=B.conj().swapaxes(-1,-2)
  den=(w+w[q])[:,None,None]
  Z=(P[0]@B@P[1][q]+P[1]@B@P[0][q])*2/den
  Zd=Z.conj().swapaxes(-1,-2)
  S1sq+=Z@Zd
  comm+=B@Zd-Z@Bdag
  bubble+=tr(Di@ch@Z@Di[q]@ch@Zd).sum()/4
 sea=(P[0]@C@P[1]+P[1]@C@P[0])/w[:,None,None]
 diag=-(P[0]@S1sq@P[0]-P[1]@S1sq@P[1])/2
 off=-(P[0]@comm@P[1]-P[1]@comm@P[0])/(2*w[:,None,None])
 # log Pf adjoint Majorana = 1/2 sum charges +/-; neutral absent, ± same coefficient.
 terms=np.array([tr(Di@ch@X).sum()/2 for X in [sea,diag,off]]+[-bubble/2])
 return terms

shape=(2,2,2,4); sites=list(itertools.product(*(range(n)for n in shape))); ix={x:i for i,x in enumerate(sites)}; V=len(sites); IC=np.eye(4*V)
def dense(t,kint,a):
 k=2*np.pi*np.array(kint)/shape
 W=3*IC.astype(complex)
 for x in sites:
  for mu in range(4):
   y=list(x);y[mu]=(y[mu]+1)%shape[mu];y=tuple(y);i=4*ix[x];j=4*ix[y];sg=-1 if x[mu]==shape[mu]-1 else 1
   phase=t*a[mu]*np.cos(k@x+k[mu]/2);u=np.exp(1j*phase)
   W[i:i+4,j:j+4]+=sg*(G[mu]-I)*u/2
   W[j:j+4,i:i+4]+=sg*(-G[mu]-I)*u.conjugate()/2
 chb=np.kron(np.eye(V),ch);ev,U=np.linalg.eigh(chb@W);D=(IC+chb@(U*np.sign(ev))@U.conj().T)/2
 return np.linalg.slogdet(D)[1]
m=dense(0,(0,0,0,1),(1,0,0,0))
for a in [(1,0,0,0),(0,0,0,1),(1,0,0,1)]:
 k=(0,0,0,1);tm=calc(shape,k,a)
 print("dense validation",a,tm,sum(tm))
 for t in [.01,.003,.001]:
  print(t,(dense(t,k,a)+dense(-t,k,a)-2*m)/(2*t*t))

```

## Normalization correction / clarification (independent root check)
The S2=V/4(...) convention above is **4 S_W** with conventional SU(2) Wilson S_W=Σ_p(1−ReTr U_p/2). Indeed fundamental link exp(iσ3 t cos/2) yields S_W Taylor t²=Σ(curl a)^2/8=V/16(...). It is the g^-2 action convention of previous deterministic Wick checker, whose beta-normalized gauge weight is exp[−β S_W], β=4/g². Thus all quoted ratios are against 4 S_W; conventional Wilson coefficient −L2/[t²]S_W = 4 r_N = (2/(3π²)) log N+O(1). The factor-four correction is only denominator naming; no Pfaffian algebra or finite values change. The formal two-branch k=0 continuation used for subtraction has distinct ± terms retained even as k→0; its transverse-minus-longitudinal sum vanishes by isotropy, and is not the actual constant-link mode.
N32 chunked run completed: components (33763.62086254,−51997.62375606,−11722.02697725,29825.93617990), L2=−130.09369087062078, r_N=.012913746785111958, r_N−logN/(6π²)=−.045611663858790445. N24 chunk agrees original to 6.4e−16 in ratio.

N40 chunked run completed, exit 0: components (82430.71499579,−127185.61871709,−28693.27419296,73187.09712441), L2=−261.0807898561616−3.42e−14i, r_N=.016567171034196422, r_N−logN/(6π²)=−.04572643439992439. No jobs remain. For conventional Wilson ratio multiply all r_N by four, N40=.06626868413678569. Finite residual variation after log subtraction is not an extrapolated continuum constant.
