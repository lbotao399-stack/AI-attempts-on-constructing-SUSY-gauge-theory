# R173: logarithm-free adaptive averaging of the original oriented mass slope

D06 Issue #300 / PR #303, operator Renko6626, native ChatGPT Astra.
Original spatial P / thermal AP Wilson–Majorana, parent
77191d4414e52623f41af7b62be738d2ff8e2772. This is a deterministic
mass-window estimate (no moving normalized law claim).

## Statement

At a fixed original field U, let H(t)=H(0)+tJ be the actual
Hermitian homogeneous mass line, J=γ5 of norm one. The argument
also works for any affine, charge-compatible Hermitian line with
||J||≤1. Keep R172's signed original P(t), positive smooth
G=D_{v,ℓ}, r_v=P/G, sharp M_u(t), pairs n=6V, and q=v/u≤1/16.
For any finite interval I of t,
\[
  \int_I \frac{G(t)}{M_u(t)}|\partial_t r_v(t)|\,dt
  \le C\,\frac{|I|+u}{u}
         \left[\sqrt{q}+n(4q)^{2\ell}\right].                  \tag{1}
\]
For fixed ℓ≥1 all constants are independent of volume and actual
pair occupancy. This needs no estimate of how likely the R172
negative-mass counterexamples are. It is not a selected-mass
or pointwise slope bound. If P(t) is identically zero the claim
is immediate; otherwise its finitely many zeros cause no problem
for the integral because R172's adjugate fixes the actual derivative.

## Proof: adaptive low-mode transport and ordered-eigenvalue variation

Tile greedily starting at the left endpoint. At the current center
here meaning left endpoint t0, let k be the number of ordinary
eigenvalues of H(t0) with |λ|≤3u/8 (both members of every paired
singular value counted). Choose s in [u/4,3u/8] away from its
two endpoints and each such |λ| by γ=c u/(k+1). Such an s exists
by deleting intervals of aggregate length less than the window,
taking c numerical and small. Eigenvalues outside this window
cannot be closer via its endpoints. Advance by h=γ/4. The finite
positive lower bound h≥c'u/(2n+1) ensures a finite tiling;
extend the final tile past I by at most C u if needed (the
fixed-field estimate holds on the larger affine path).
Eigenvalue Lipschitz continuity with constant one implies that
the spectral projection Π(t)=1_{[-s,s]}(H(t)) has fixed rank at
most k and both spectral cut distances ≥γ/2 across the tile.
It also keeps all k initially counted eigenvalues in |λ|≤u/2.
Thus there are at least k/2 small paired singulars at each t.

The spectral derivative has ||Π'(t)||≤C/γ. For either halfline
at ±s differentiate its Riesz integral along the vertical line;
the product of two resolvents has norm at most
[(γ/2)^2+y²]^-1, integrable with cost C/γ. To justify the
vertical formula at fixed finite N, use a large rectangle covering
the chosen part of the real spectrum; all other derivative
segments tend to zero by the quadratic resolvent decay.
Subtract the two halfline formulas.
Use Kato's parallel transport U'(t)=[Π',Π]U, starting with identity,
so U carries Π0 to Π(t). The compressed transported block
A(t)=Π0 U*H U Π0 has A'=Π0 U*J U Π0: compression of [H,[Π',Π]]
vanishes because H preserves Π and [Π',Π] is off-diagonal.
Consequently ||A'||≤1 and ||A''||≤C/γ, and h||A''||≤C.

For its d≤k ordered eigenvalues λ_j, let F_j be the sum of the
j smallest. The Ky Fan minimum over rank-j projections shows
F_j−j||A''||∞ t²/2 is concave, being an infimum of concave
functions; F_j is j-Lipschitz by Weyl. Thus its almost-everywhere
derivative has a BV representative with variation
≤C j(1+h||A''||∞). Differences of successive sums show
TV(λ'_j)≤Cj and |λ'_j|≤1. This handles eigenvalue collisions
without assuming a gap *inside* the transported low block.
For f_v(λ²)=1/(1+(λ/v)^(2ℓ)), let Φ'_v(x)=f_v(x²)
and Φ_v(0)=0. Then ||Φ_v||∞≤C v. BV integration by parts gives
\[
 \int_{\rm tile} f_v(\lambda_j^2)(\lambda'_j)^2
  =[\Phi_v(\lambda_j)\lambda'_j]_{\partial{\rm tile}}
      -\int_{\rm tile}\Phi_v(\lambda_j)\,d\lambda'_j
  \le C v (1+j).
\]
One-sided endpoint representatives of λ'_j suffice.
Cauchy–Schwarz thus pays the integral of
f_v(λ_j²)|λ'_j| by C sqrt(h v (1+j)).
The sum on the whole retained block costs
C(k+1)^(3/2) sqrt(hv).

In R172's exact half-trace derivative, use the spectral diagonal
along the line; the almost-everywhere eigenvalue slope gives it
also at ordinary degeneracies (or differentiate each symmetric
spectral trace). P/M_u cancels the chosen singular value at
cost 1/u, and all other small pairs contribute ≤2^(1−k/2).
Hence the low integral per tile is at most
\[
 C\, (h/u)\,\sqrt{q}\,(k+1)^2 2^{-k/2}\le C'(h/u)\sqrt q ,
\]
using h∼u/(k+1). The high block has |λ|≥u/4, all slopes bounded
by one and every cofactor ratio after division by its chosen
singular value at most 1/u; it costs C(h/u)n(4q)^(2ℓ).
Summing tile lengths ≤|I|+C u proves (1). The exponential
small-pair factor absorbs the entire finite-rank variation cost,
not an assumed soft rank cutoff or a logarithmic loss.

## Exact limit of this estimate

At u=λa, a∼N^-1/2, v∼(log N)^2/N and fixed ℓ=5, a window
of length comparable to u has pointwise integral
O(sqrt(a) log N), up to the negligible high tail (n=6V).
The bound is fieldwise only. It would give a normalized
homogeneous mass integral multiplied by a *common dominating*
\(\int e^{-E}\sup_{t\in I} M_u(t,U)/Z_t\,dU\).
A bound on every individual Z_u(t)^sharp/Z_t does not bound
this common envelope. The positive transfer state Fisher
bound on main is not a density domination for full signed
Euclidean gauge histories. Finite-rank local marked profiles
do admit the needed comparison, proved in the companion note.
No physical Ward-root selection, R160 held H4, seam transfer
to an old measure, or general critical signed margin is claimed.
