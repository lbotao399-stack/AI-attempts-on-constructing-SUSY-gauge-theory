# Direct numerical sign trace at canonical M=1, N=12 chart (loose cap)

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

Use the same 22:42 native AP sparse Wilson stencil and exact rational gauge-link profile, evaluated in Float64. The candidate canonical signed index is (-operatorname{Tr}operatorname{sign}(H)/2). We attempt an independent direct endpoint trace estimate; no extrapolation of the 23:12 observed spectral brackets.

In each complete replicate partition all 248832 spin/color/site variables by 4 spin labels and location `(x1+2 x2+3 x3+4 t) mod 12`; arbitrary same-color lattice displacements of Manhattan length 1 or 2 are impossible (N=12 periodic wrapping preserves the linear color). Each sector gets independent Z4 phases; the trace estimate conditional on p is unbiased exactly in exact arithmetic, since independent phases mixed products average to zero. The free AP control sign applies using FFT with the AP momentum twist; its trace vanishes exactly at each momentum by spin trace. Thus the correlated difference reduces likely variance without changing expectation. Chebyshev interpolation for p(λ)=λ f(λ²), f(x)=x^−1/2, assumes a spectral gap at least a (not certified). The upper end ||H||≤7 is rigorous: each direction sum of orthogonal spin projectors times adjoint unitary forward/backward AP shifts is itself unitary, and diagonal canonical scalar is 3. A sampled scalar error is not an interval derivative or analytic upper bound. Even with exact uniform polynomial error ε, absolute trace bias must carry nε, and index bias must carry nε/2. Between-replicate differences quantify observed statistical sensitivity, not rigorous confidence. Do not round any estimate to an integer.

Reproducer: omit the solve branch from the 22:42 code after H assembly, append:
```python

M=1.
Hm=(H-sp.diags(gamma,format='csr')).tocsr()
a=float(sys.argv[1]); deg=int(sys.argv[2]); reps=int(sys.argv[3]); NC=12
B0=int(sys.argv[4]); lo=a*a; hi=49.
co=np.polynomial.chebyshev.chebinterpolate(lambda x:1./np.sqrt((hi+lo+(hi-lo)*x)/2),deg)
mesh=np.r_[np.linspace(lo,hi,200000),np.geomspace(lo,hi,200000)]
err=np.max(abs(np.sqrt(mesh)*np.polynomial.chebyshev.chebval((2*mesh-hi-lo)/(hi-lo),co)-1))
print('assumed gap, deg, observed scalar uniform-bias grid and n times',a,deg,err,n*err,flush=True)
ms=[2*np.pi*(np.fft.fftfreq(N)+(0.5/N if j==3 else 0)) for j in range(4)]
mesh=np.meshgrid(*ms,indexing='ij')
dw=sum(1-np.cos(y) for y in mesh)-1
hs=dw[...,None,None]*g5+sum(np.sin(y)[...,None,None]*(1j*g5@g) for y,g in zip(mesh,G))
hs/=np.sqrt(dw*dw+sum(np.sin(y)**2 for y in mesh))[...,None,None]
phase=np.exp(-1j*np.pi*np.arange(N)/N)[None,None,None,:,None,None,None]
def free(V):
    X=V.reshape((N,)*4+(4,3,-1))
    U=np.fft.fftn(X*phase,axes=(0,1,2,3))
    Y=np.einsum('...ij,...jcb->...icb',hs,U)
    y=np.fft.ifftn(Y,axes=(0,1,2,3))*phase.conj()
    return (X.conj()*y).sum(axis=(0,1,2,3,4,5)).real
geoc=(coord@np.arange(1,5))%NC
idsall=[(12*np.flatnonzero(geoc==c)[:,None]+3*s+np.arange(3)).ravel() for s in range(4) for c in range(NC)]
rng=np.random.default_rng(234207)
t0=time.time()
for rep in range(reps):
    tot=0; prev=0; raw=0; freev=0
    for off in range(0,len(idsall),B0):
        ix=idsall[off:off+B0]
        V=np.zeros((n,len(ix)),complex)
        for j,z in enumerate(ix): V[z,j]=(1j)**rng.integers(0,4,len(z))
        W=Hm@V
        def A(X):return (2/(hi-lo))*(Hm@(Hm@X))-((hi+lo)/(hi-lo))*X
        T0=V; T1=A(V)
        def dot(T): return np.vdot(W,T).real
        R=co[0]*dot(T0)+co[1]*dot(T1)
        for k in range(2,deg+1):
            T2=2*A(T1)-T0
            R+=co[k]*dot(T2)
            T0,T1=T1,T2
            if k==deg-16:R0=R
        Fc=free(V).sum()
        raw+=R;freev+=Fc
        tot+=R-Fc;prev+=R0-Fc
        print('probe block',rep,off,'p',R-Fc,'cumulative',tot,'elapsed',time.time()-t0,flush=True)
    print('COMPLETED rep',rep,'trace est',tot,'degree_minus_16',prev,'raw',raw,'free control draw',freev,'sec',time.time()-t0,flush=True)

```
Run two invocations on stdin `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -uB - .70 56 2 8` and `... .58 70 1 8`.
