# Native N=12 seam (loose cap): paired numerical Wilson-flow brackets

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

Use the identical rational-profile adjoint AP Wilson operator constructed at 22:42 (248832 × 248832, 6009024 nonzero entries in Float64). No new gauge profile or collar. Compute low squared eigenvectors of H_W(M)^2, QR them to correct complex-ARPACK orthogonality in degenerate subspaces, then diagonalize projected H_W(M) to restore the sign. Track Kramers pairs across adjacent endpoints by overlaps. H'(M)=-γ5, so negative chirality gives upward spectral flow. The total overlap index is −Tr sign(H_W(1))/2 and the starting index at negative M is zero; two upward Kramers crossings would contribute −4 locally. Proving total index needs exhaustive coverage and verified complement gap; no claim of exact overlap zero-mode count.

Reproducer: use the 22:42 Python gauge assembly and replace its squared-window solve branch with the following. Run twice, `OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 python -uB - H2 .113 .121` and `... H2 .185 .198`, with code on stdin.
```python
else:
  for M in map(float,sys.argv[2:]):
    Hm=H-sp.diags(M*gamma,format='csr')
    ts=time.time()
    a=la.LinearOperator((n,n), matvec=lambda v: Hm@(Hm@v),dtype=np.complex128)
    en,Q=la.eigsh(a,k=4,ncv=26,which='SA',tol=1e-7,maxiter=400)
    Q=np.linalg.qr(Q)[0]
    w,v=np.linalg.eigh(Q.conj().T@(Hm@Q))
    P=Q@v
    if 'last' in locals(): print('pair overlap magnitudes',np.linalg.svd(last.conj().T@P,compute_uv=False),'overlap²',abs(last.conj().T@P)**2,flush=True)
    last=P
    print('M',M,'e',w,'H^2',en,'res',np.linalg.norm(Hm@(Q@v)-(Q@v)*w,axis=0),'chirality',np.sum((Q@v).conj()*(gamma[:,None]*(Q@v)),axis=0).real,'sec',time.time()-ts,flush=True)


```

### Candidate certificate after numerical exploration

On each small bracket I around midpoint m, let Q be the fixed Kramers plane and partition H(M) into Q and Q-perp blocks. If a verified lower singular bound g0 for the Hermitian Q-perp block at m exceeds radius(I), `||H(M)-H(m)||=|M-m|` maintains invertibility and inertia on the complement. The exact endpoint short Schur matrix differs from Q*H(M)Q by no more than the squared residual norm of the off-diagonal block divided by g0−radius(I). If the corrected/enclosed endpoint matrices are negative and positive definite respectively, this proves upward net crossing count 2 without full-space eigendecomposition. Other mass intervals still need a gap certificate. In particular the previous M=1 numerical |H|-minimum .7673 would, IF certified above .75, exclude crossings above M=.25 by the same unit Lipschitz bound. Neither lower bound follows just from small Ritz residuals.

### Completed signed endpoints (initial)

At M=.113 the signed doublets are −.07367332 and −.00352653, chiralities −.92968716 and −.88384203, with maximum signed residual 1.50e−13. The 22:42 QR-corrected endpoint at M=.120 gave −.06716062 and +.00265871 with chiralities −.93107337 and −.88337803 and residual ≤2.45e−13. Thus the near-zero weak branch is numerically bracketed upward in [.113,.120] (linear estimate .11699). The interpolation is numerical, not a verified complement or exhaustive inertia assertion.

At M=.185 the signed doublets are −.00628387 and +.05998358, chiralities −.94132401 and −.88105401, maximum residual 5.04e−13. The targeted QR signed .198 endpoint is underway. Previous provisional projected sign at .25 was positive but lacked QR orthogonalization; do not use its projection as corrected bracket output.
