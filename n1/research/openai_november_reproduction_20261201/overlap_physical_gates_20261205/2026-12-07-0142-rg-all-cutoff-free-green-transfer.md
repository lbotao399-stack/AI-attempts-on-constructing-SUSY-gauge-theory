# Support-weighted native Wilson inertia transfer: every cutoff N ≥ 36 from an isotropic 18 reference

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

The exactly admitted rational compact defect is unchanged after embedding the spatial support in a larger torus and relocating the AP temporal sign to an untouched link. Its support lies in spatial [-5,5] and temporal [1,12] in the padded frame; a 12-cube enclosing box suffices. This note does **not** certify the isotropic \(18^4\) reference itself. It reduces the remaining transfer to one signed endpoint with a modest gap.

For the true perturbation \(B\), let \(w_x\) sum the norms of incident oriented changed hopping blocks, \(D_w=\operatorname{diag}\sqrt{w_x}\). Each changed block norm is \(2|\operatorname{Im}q_{xy}|\) with the exact rational link quaternion q; spin projector has norm one. Weighted Schur gives \(B=D_w K D_w\) with \(\|K\|\le1\), on the nonzero support. At any gapped reference \(H_\mathrm{ref}\), the inverse of \(I+K D_w H_{0,\mathrm{ref}}^{-1}D_w\) has norm at most \(1+\max w/g_\mathrm{ref}\) by the resolvent identity. If
\[
\left\|D_w(H_{0,\mathrm{new}}^{-1}-H_{0,\mathrm{ref}}^{-1})D_w\right\|
 < (1+\max w/g_\mathrm{ref})^{-1}
\]
then the affine interpolation of the two compressed Green kernels has no zero in the reduced inertia form. For a singular K, simply express the relative Schur proof on its nonzero range and use the equivalent full \(I+K G\) invertibility test. The exact relative-inertia result of 01:12 gives equality of canonical endpoint index; no gauge-history interpolation is assumed.

## Executed direct 18 to 36 comparison

Read every real scalar and vector coefficient of the actual AP finite free Green difference on all separations in the compact box. The code below uses explicit direct DFT axes, no FFT accuracy assumption. At displacement x, it bounds the spin-block norm by \(|a(x)|+\sqrt{\sum_{i=1}^4 b_i(x)^2}\); the free coefficients are real by Fourier parity. All \(12^4=20736\) potential sites enter, with strict upper weights \(\widehat w_x\), avoiding any floating decision as to exact support. With a positive stored dyadic vector z, the scalar positive Schur upper is \(\max (Wz)_x/z_x\), \(W_{xy}=\sqrt{\widehat w_x\widehat w_y}\) times the free spin bound.

Arithmetic envelope under ordinary round-to-nearest binary64 with no reduced precision, and standard absolute dot-product bounds (including paired/FMA associations): use exact integer modular reduction of phase numerators. Angles lie in [-π,π], and \(\pi\)'s binary64 rounding plus the division and multiplication give argument error below \(3\cdot10^{-15}\). The 24-term sine/cosine recurrence has tail bounded by \(\pi^{48}/48!<10^{-37}\), and recurrence/addition errors bounded by \(2\cdot10^{-13}\) using the sum of absolute series terms for each function (<12) and under 100 accumulated roundings per summed term. For M=1, the exact symbol denominator is \(W^2+\sum\sin^2 p\ge1\), with \(|W|\le7\). The stated trigonometric bounds give error \(<9\cdot10^{-13}\) in W and \(<1.6\cdot10^{-11}\) in the denominator. Quotient error is \(<2\cdot10^{-11}\), because the exact symbol components have modulus at most one. Four normalized direct DFT stages use absolute row sums one in the exact matrices and complex inner length at most 36, allowing the conservative \(2\cdot10^{-10}\) absolute per real kernel coefficient (explicit additive \(6\cdot 2\cdot10^{-10}\) for the two-volume scalar/vector block difference). Integer seed quaternion numerators fit binary64 exactly; all original Cayley denominators exceed 800/481, subsequent ones are at least one; ordinary four-term quaternion products, norm, divisions, and at most eight incident norm additions give \(<10^{-10}\) absolute weight error. The code adds \(10^{-10}\) before square root and a positive factor afterward. All final weighted sums have positive entries, inner length 20736, and the reported \(1+10^{-8}\) upward inflation covers row products, sums and division. Earlier iterations need not be approximations to any theoretical vector: every stored positive z supplies its own row-bound test. The exact scalar majorant is symmetric by Fourier parity (a is even and b is odd), so its positive row estimate bounds the operator norm. The floating surrogate need not itself be symmetric: its upward-enclosed ratios dominate those of the exact symmetric majorant.

Measured maxima with this envelope: uniform row \(0.01409930\), iterated positive row \(0.008288315\) (six updates). Use \(<0.00830\) and \(\max_x w_x<7.732\). These are one-sided upper bounds, never lower bounds for the true norm.

## Executed uniform bound from 36 to all N≥36, with exact AP absolute image tail

Put \(u_j=1-\cos p_j\), \(T=\sum_{j\ne i}u_j\), \(P=\sum_{j<k,\ j,k\ne i}u_j u_k\), \(C=1+2P\), \(B_i=2T\), \(A_i=C+B_i\). The free denominator in direction i is \(A_i-B_i\cos p_i\). Its one-dimensional inverse Fourier coefficients are
\[
 c_n=\rho^{|n|}/\sqrt{A_i^2-B_i^2},\qquad
 \rho=B_i/(A_i+\sqrt{A_i^2-B_i^2})\le1/2 .
\]
Indeed \(C\ge T/2\): trivial if \(T\le2\), and for \(T\ge2\) use \(2P=T^2-\sum u_j^2\ge T^2-2T\) and \((T-2)(T-\tfrac12)\ge0\). It follows that \(A_i/B_i\ge5/4\); handle \(B_i=0\) by continuity. The numerator \(W=T-\cos p_i\) gives for \(|n|\ge1\) the coefficient \(a_n=(T-A_i/B_i)c_n\). Its absolute value is at most \(2\cdot2^{-|n|}\): the T contribution uses \(T/\sqrt{1+4T}\le6/5\), and the other contribution uses \(A_i/(A_i+\sqrt{A_i^2-B_i^2})\le1\), \(\rho^{|n|-1}\le2^{1-|n|}\). Both terms before taking their difference are nonnegative. The i-direction sine coefficient has norm \(\rho^{|n|}/B_i\le2^{-|n|}\), because \(\rho/B_i\le1/2\); the other three have total Euclidean norm at most \(\sqrt3\,2^{-|n|}\). Integrate over the other momenta and select the largest displacement coordinate. For every nonzero lattice displacement this proves the infinite-volume spin-block bound \(4\cdot2^{-\|x\|_\infty}\).

The AP periodic coefficient is the exact image sum with sign \((-1)^{n_t}\) on wrap n. For the 36-versus-any-\(N\ge36\) difference the common infinite-volume term cancels. In each image with \(\|n\|_\infty=1\), increasing N cannot decrease \(\|\Delta+N n\|_\infty\), as \(|\Delta_i|\le11\). Sum 80 such terms at N=36 with the doubled constant eight, and add \(10^{-14}\) for all farther images; their total is bounded by \(8\sum_{k\ge2}(64k^3+16k)2^{-36k+11}<10^{-14}\). This is an absolute AP bound, not a cancellation assumption. The code below evaluates the positive row upper across every potential site, obtaining \(0.00077822\); use \(<0.00079\). Its powers of two are exact in the first shell (exponents at most 47), and the row arithmetic has the same upward inflation.

Therefore **every** \(N\ge36\) is within weighted Green distance \(0.00909\) of the isotropic 18 reference. If the actual \(18^4\) endpoint reaches a certified gap \(g>.072\) and index −4, then the same exact index follows on every originally admitted padded cutoff \(N\ge36\) (or any selected subsequence), since \(1/(1+7.732/.072)>0.00922\). The reference, not the far-volume estimate, is now the hard part; this conclusion does not determine minimal overlap nullity.

## Reproducer 1: direct comparison

```python
import numpy as np, math, time, sys
T0=time.time()
def sc(x):
    # input within [-pi,pi], nearest representable pi used in calls
    x=np.asarray(x,float); y=x*x
    c=np.ones_like(x); s=x.copy(); ct=c.copy(); st=s.copy()
    for k in range(1,24):
        ct*= -y/((2*k)*(2*k-1)); st*= -y/((2*k)*(2*k+1))
        c+=ct; s+=st
    return c,s
def phase(a):
    # a is 2*pi times rational; integer step used for modular angle reduction.
    c,s=sc(a)
    return c+1j*s
def mulaxis(a,f,j):
    x=np.moveaxis(a,j,-1)
    y=x@f.T
    return np.moveaxis(y,-1,j)
def inverse(L, pts):
    ind=np.arange(L,dtype=np.int64); scs=[]; Fs=[]
    for j in range(4):
        n2=2*ind+(j==3)
        p2=(n2+L)%(2*L)-L
        c,s=sc((p2.astype(float)/L)*math.pi)
        scs.append((c.reshape([L if h==j else 1 for h in range(4)]),s.reshape([L if h==j else 1 for h in range(4)])))
        a2=(ind[:,None]*n2[None,:]+L)%(2*L)-L
        Fs.append(phase((a2.astype(float)/L)*math.pi)/L)
    W=sum(1-c for c,s in scs)-1
    den=W*W+sum(s*s for c,s in scs)
    si=tuple(pts[j]%L for j in range(4))
    psgn=1-2*((pts[3]//L)%2)
    out=[]
    for src in [W]+[1j*s for c,s in scs]:
        a=(src/den).astype(np.complex128,copy=False)
        for j in range(4): a=mulaxis(a,Fs[j],j)
        v=a[si]*psgn
        print('kernel',L,len(out),'imag',np.max(np.abs(v.imag)),'absmax',np.max(np.abs(v.real)),'secs',time.time()-T0,flush=True)
        out.append(v.real)
    return np.array(out)
def weights():
    n=12; R=5; xs=np.indices((n,n,n)).reshape(3,-1).T-6
    def quats(x):
        r=np.sum(x*x,axis=1); q=np.zeros((len(x),4)); q[:,0]=1
        f=r<R*R; r=r[f]; u=R*R-r;c=R*R*r
        q[f]=np.column_stack([c-u*u,2*R*u[:,None]*x[f]])/(c+u*u)[:,None]
        return q
    q=quats(xs); W=np.zeros((len(xs),12))
    for mu in range(3):
        y=xs.copy(); y[:,mu]=(y[:,mu]+7)%12-6
        j=(y+6)@np.array([144,12,1]); z=q[j]
        v=-q[:,0,None]*z[:,1:]+z[:,0,None]*q[:,1:]-np.cross(q[:,1:],z[:,1:])
        h=(q*z).sum(1); v/= (1+h)[:,None]
        for t in range(1,12):
            a=v*t/11
            b=4*np.linalg.norm(a,axis=1)/(1+(a*a).sum(1))
            W[:,t-1]+=b; W[j,t-1]+=b
    b=2*np.linalg.norm(q[:,1:],axis=1)
    W[:,10]+=b;W[:,11]+=b
    X=np.column_stack([np.repeat(xs,12,axis=0),np.tile(np.arange(1,13),len(xs))])
    return X,np.sqrt(W.ravel()+1e-10)*(1+1e-13)
ref=int(sys.argv[1]) if len(sys.argv)>1 else 18
tar=int(sys.argv[2]) if len(sys.argv)>2 else 36
X,w=weights()
dd=tuple(2*(X.max(0)-X.min(0))+1); middle=np.array(dd)//2
pts=np.indices(dd).reshape(4,-1)-middle[:,None]
K=inverse(tar,pts)-inverse(ref,pts)
Kerr=2e-10
a=(abs(K[0])+np.sqrt((K[1:]**2).sum(0))+6*Kerr+1e-12)*(1+1e-12)
st=np.array([dd[1]*dd[2]*dd[3],dd[2]*dd[3],dd[3],1])
key=X@st; k0=middle@st
def mv(z):
    q=w*z
    y=np.empty(len(w))
    for j in range(0,len(w),64):
        y[j:j+64]=w[j:j+64]*(a[key[j:j+64,None]-key[None,:]+k0]@q)
    return y
print('all sites',len(w),'max weight squared',max(w*w),flush=True)
z=np.ones(len(w))
for j in range(7):
    y=mv(z)
    rr=y/z
    print('positive row bound',j,max(rr)*(1+1e-8), 'min ratio',min(rr),'secs',time.time()-T0,flush=True)
    z=y/np.mean(y)
```

## Reproducer 2: uniform image bound

Replace the first reproducer below `def weights` (keep its definition) from `ref=int(...)` onward with this block.

```python

from itertools import product
X,w=weights()
dd=tuple(2*(X.max(0)-X.min(0))+1); middle=np.array(dd)//2
pts=np.indices(dd).reshape(4,-1)-middle[:,None]
acc=np.zeros(pts.shape[1])
for b in product((-1,0,1), repeat=4):
    if not any(b):continue
    dr=pts+36*np.array(b)[:,None]
    acc+=np.ldexp(1.0,-np.max(np.abs(dr),axis=0))
# Uniform 36 vs any N>=36: twice C=4 for free kernel envelope.
# For farther copies: max |36*n_j+offset_j|>=36k-11; total first omitted k=2 shell and smaller geometric tail <1e-14.
a=(8*acc+1e-14)*(1+1e-11)
st=np.array([dd[1]*dd[2]*dd[3],dd[2]*dd[3],dd[3],1])
key=X@st; k0=middle@st
for run in (0,):
 y=np.empty(len(w))
 for j in range(0,len(w),64):
    y[j:j+64]=w[j:j+64]*(a[key[j:j+64,None]-key[None,:]+k0]@w)
 print('tail norm',max(y)*(1+1e-8), 'scalar envelope max',max(a), 'secs',time.time()-T0)
```

Independent audit checked the support-weighted Schur identity, the constant four in the exact free kernel, the uniform AP image tail, and the direct arithmetic budget under the stated model.