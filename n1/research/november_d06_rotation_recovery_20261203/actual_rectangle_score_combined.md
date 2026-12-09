# Combined reflected-moment / rectangle-score refinement

R94 D06 Issue #300 / PR #303, Renko6626, native Dot root.
Input 54affc94e0b621373a2495bf75c22a664a1f3655. Combine the two
same-law estimates in rectangle_score.md and actual_reflected_strip_moments.md.
The same score dictionary can grow as L<=beta^eta for ANY fixed eta<1/8.
The actual lower bound remains g>0; the upper remains C L^5.
No improvement of the physical residual is inferred from the larger family.

The half-kernel proof of the reflected chord moment uses real Euclidean
matrix components, and works equally for the FUNDAMENTAL representation:
view a fundamental complex 2-by-2 matrix as an eight-dimensional real
vector with Frobenius inner product Re Tr(A^*B). Gauge action at the
common central left/right endpoints is real orthogonal, so the full
Frobenius pairing of the radial maps is original gauge invariant.
Its components in temporal gauge are bounded real gauge coefficients
(real and imaginary parts), with exactly the same central-site shared
variable and remote P as in the strip proof. Reversal simply exchanges
the straight time transports (identity on the open temporal chart)
and leaves the oriented spatial short bond unchanged. Thus (1)-(4)
of actual_reflected_strip_moments apply verbatim, using the fundamental
unit chord ||1-U_p||²=4 I_p and R84 fixed moments. This does not assume
RP of the compressed law, nor compare to a new fundamental matter
regulator; only the bounded gauge representation in the spectator
changes. Work on the same compatible fixed/joint calendars of R78.

In particular, for each FIXED real p>=1,
```
|| ||1-U_R||_HS ||_(2p) <= C_p beta^-1/2 (1+l)^(1-1/(2p)).
```
Use the exact Hessian isolation (3)-(4) from rectangle_score.
The elementary lower energy bound is even improved to
E c_R²>=1-C L/beta by the p=1 estimate. Per-shape incidence O(l),
Minkowski and Cauchy in the shape amplitudes give
```
|| |xi_e| ||_(2p) <= C_p beta^-1/2 L^(5/2-1/(2p)) ||v||
```
because sum_(l<=L) l^(4-1/p)=O_p(L^(5-1/p)).
Here all fixed moments are in the actual same law and xi_e is the
actual real-component gradient; no uniform-in-p bound is needed.

For the beta times negative Wilson Hessian lower cost, choose a
fixed Q>1 and p=Q/(Q-1). Hölder pairs sqrt(I_unit) in L^Q
(cost C_Q beta^-1/2 by R84) and xi_e² in L^p (cost
C_p beta^-1 L^(5-1/p)||v||²). Thus per V||v||², its
negative bound is
```
C_Q beta^-1/2 L^(4+1/Q).
```
For the fermion Hessian good-jet term use instead p=Q>2
and h in L^(Q/(Q-1)) on the same normalized edge/field measure.
Its L¹ <=Clog(2+beta), L²<=C beta by R93 B3,
and interpolation with weight 2/Q on L² gives
C_Q beta^(2/Q) (log(2+beta))^(1-2/Q). Using xi² in L^Q,
the normalized negative cost is bounded by
```
C_Q L^(5-1/Q) beta^(-1+2/Q) (log(2+beta))^(1-2/Q)
       + C L^4/beta + sp.
```
The last two terms use the L² gradient and the same bad-set bound
as rectangle_score. Both normalized negative costs tend to zero
for any fixed eta<1/8: choose Q sufficiently large, depending only
on eta, so eta(4+1/Q)<1/2 and eta(5-1/Q)<1-2/Q.
For instance eta=3/25 and Q=8 satisfy both strictly.
The finite-row Hessian upper estimate remains C V L^5||v||²,
Ric and Wilson absolute cost are no larger; the fermion good estimate
above is certainly O(V L^5||v||²). Coercivity g and upper C L^5
follow unchanged by weighted Bochner and exact coordinate isolation.
The entire Chebyshev projection proof, including point-to-set
and physical angular price a² D^8 with D=(1+r+L)L^(5/2),
holds for this refined interval of eta without modification.

This corollary still proves no uniform fraction of q captured by the
growing score roster or a bound on its score-orthogonal residual.
The result is a same-history, source-preserving contact/exterior
screening and not an actual physical transfer spectral gap.
