# R173: a normalized original local-source average at physical clipping scale

D06 Issue #300 / PR #303, Renko6626, native ChatGPT Astra, original
AP/P Wilson–Majorana, parent 77191d4414e52623f41af7b62be738d2ff8e2772.
Frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. This is a conditional
source-window theorem in the actual interacting signed normalization;
it does not prove the tuned physical clipping margin required.

## A genuinely local mark allows the moving-law comparison

Start from any actual real Wilson base profile and vary a fixed
finite-support additive mass marker H(t)=H(0)+tJ. Here J=γ5 times
the real site multiplier; a unit single-site mark has rank and
trace norm 12. More generally the proof holds for an affine
charge-compatible tangent with uniform rank d and
||J||_1≤L>0, even if J is field dependent but independent of t.
Leave the original gauge action and original Berezin sources intact.
Let Z_0>0 be the true signed partition at the base, and write
B=Z^sharp_{u,0}/Z_0, with sharp Fermi clip M_{u,t}.
As in R172, let G_t=D_{v,ℓ}(H(t)), r_t=P_t/G_t and
f_v(x)=v^(2ℓ)/(x^ℓ+v^(2ℓ)).
Set
\[
        T=\frac{2u}{L}\log\!\left(1+\frac1{2B}\right).
\]

For each fixed actual gauge field,
\[
 |\log M_{u,t}-\log M_{u,0}|\le L|t|/(2u).
\]
Indeed log M_u is half the trace of log max(|H|,u).
Smooth the scalar piece, keeping derivative bounded by 1/u,
differentiate the finite spectral trace, and pass to the limit
in the endpoint inequality. The sharp crossings need no derivative
hypothesis. The exact adjugate derivative
P'_t=(1/2)Tr[(P_t H(t)^-1)J] obeys
|P'_t|≤ M_{u,t}L/(2u), including zeros by continuity.
Integrating this inequality and then the unchanged gauge weight gives
\[
 \frac{|Z_t-Z_0|}{Z_0}
 \le B\,[e^{L|t|/(2u)}-1].
\]
In particular for |t|≤T, Z_t≥Z_0/2 and M_{u,t}≤3M_{u,0}/2,
uniform at all fields. This is a real source interval of order u
when the rank, trace norm and physical-radius B are bounded.
It does not transfer the clipping margin across a homogeneous
extensive perturbation of the same width.

## Coarea and the actual normalized bound

For a fixed real level z and fixed field, the polynomial
det(H(0)+tJ−z) has degree ≤d in t. It is not identically zero
unless z is among the finite base eigenvalues. This is just
multilinearity after a basis change exposing rank d. Ordered
real eigenvalues are Lipschitz on a finite interval and the
one-dimensional area formula gives
\[
 \int_I\sum_j|\lambda'_j(t)| f_v(\lambda_j^2(t))\,dt
 \le d\int_{\mathbb R} f_v(z^2)\,dz\le C_\ell d v .
\]
Here repeated branches at a root are counted: if k eigenvalues
equal z at t0, determinant vanishing order is at least k, e.g.
each eigenvalue factor vanishes at least linearly in the
Lipschitz upper bound, with other factors bounded. Constant
branches contribute zero, and the exceptional finite levels
have measure zero. The determinant of the Hermitian line may
be identically zero at z=0; in that case the original P_t and
oriented derivative are identically zero, not undefined.

The original exact R172 expression satisfies
(G_t/M_{u,t})|r'_t|≤(1/(2u))Σ_j f_v(λ_j²)|λ'_j|,
using the complementary paired product (no high-gap or sign
assumption). Apply the coarea bound fieldwise and use the common
domination of M_{u,t}/Z_t by 3 M_{u,0}/Z_0 on this interval.
The final estimate holds in the true changing normalization:
\[
 \int_{-T}^T \frac1{Z_t}\int e^{-E} G_t|r'_t|\,dU\,dt
       \le C_\ell B\,d\, v/u.                                \tag{1}
\]
A fixed uniformly bounded gauge spectator in the absolute integral
costs its essential supremum; no change to underlying gauge action.
Equivalently writing t=u s, the integrated left side uses the
physically scaled marker derivative ∂_s, on a window |s|≤T/u.
For bounded B and a fixed local mark, this is also a window-average
bound (up to a constant depending on L,B). At v∼(log N)^2/N_min,
u=λa, a=P/N∼N^-1/2 and comparable sides, this is O(B d a log²N)
with fixed ℓ. The estimate is both at the actual seam and normalized
by the original signed Z_t; no evolution of a positive auxiliary
denominator replaces it.

This does NOT bound the value at t=0, select a uniform
pointwise mass or an extensive physical smearing array, prove B
at a Ward-tuned base, pay the held angular covariance or close D06.
To use it for a source family one must explicitly justify the
source-window average and its conversion to the desired marked
functional, including exact contact handling. The adaptive proof
in the other note pertains instead to the full-rank homogeneous
fieldwise average and needs additional moving-law input.
