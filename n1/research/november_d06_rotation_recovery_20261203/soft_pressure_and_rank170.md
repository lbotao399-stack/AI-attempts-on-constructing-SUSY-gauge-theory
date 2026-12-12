# R170: exact paired soft-source rank and centered clipping pressure

D06 Issue #300 / PR #303, operator Renko6626, original Wilson–Majorana
spatial P / thermal AP, parent 2330906e7d211c0c1eeb0da0b78c09c4d8909ee1.
Notation and conventions in [physical soft window](physical_soft_window170.md).
No mass tuning, physical hierarchy, H4 closure or score is claimed.

## 1. Exact cofactor envelope; no assumed good event

Write s_1≤…≤s_n for the original paired singular values. The unit-row
absolute (2j)-source comass is exactly W_j=∏_{i>j}s_i. Invertibly the
absolute square of an ordered word is |P|² times the absolute determinant of
the original skew inverse compressed by the row matrix and its
transpose. Its absolute exterior norm is at most
|P|²∏_{i≤j}s_i^-2: each exterior row factor has norm ≤1 by Gram/Hadamard,
and the first 2j inverse singular values come in equal pairs. Equality
chooses the j softest unitary skew pairs. This identity extends
through singular matrices because the exact source polynomial and
the supremum over the compact unit-row product are continuous.
It removes the combinatorial volume factor in the R169 envelope.
Let M_u=∏max(s_i,u). Exactly M_u=max_{0≤j≤n} u^j W_j,
because increasing j replaces the next smallest s_i by u.

Denote Z_u=∫M_u e^-E. On G={P>0,s_1≥u/2}, even if G is small,
the original weighted stencil inverse gives a crossed contracted
word bound C_k u^-k exp(-cud) times P (same weight/seam as R169).
On its complement M_u≤2(M_u−P): obvious for P≤0, otherwise the
smallest pair is <u/2 and P≤M_u/2. Thus on the whole space ordinary
absolute complementary control on G^c and R169 on G imply
\[
 |\langle T_{LR}\rangle|
 \le C_k u^{-k}\{(Z_u/Z)e^{-cud}+2(Z_u/Z-1)\}.
\]
Bounds for finite physical terms with bounded spectators pick up
their explicit norm and polynomial factors. No posited good-event
tail or gap assumption is needed; the inverse is only used on G.
At u/(a log N)→∞ an original inverse-polynomial odd signal forces
at least inverse-polynomial Z_u/Z−1, not an upper bound or an
annealed lower exponential. Strict subpole estimates on this ratio
(in the fixed subpole window with their prescribed u) do not
transfer to tuned masses.

## 2. Soft occupancy budget for multiple odd clusters

Use the sharp B from the companion with s=u assigned high. Put
T_low=exp(-q_B)T in the full exterior source algebra. By unitary skew
coordinates, each paired factor has vacuum coefficient s_i and
source coefficient a fixed signed multiple of p_M(s_i²) if s_i<u
and zero otherwise; the overall original unitary orientation is fixed
including the original Berezin prefactor. A zero pair has s_i=0,
p_M(0)=1 and must be saturated. Consequently T_low has degree
≤2r at that field, r=#{paired s_i<u}, including singular fields.
This claim does not require choosing a consistent gauge-dependent
frame: the operator definition is independent of the diagonalization.
The pointwise coefficients follow by first taking nonzero soft pairs
in that same frame, retaining the equality convention at other pairs.
For 2j unit rows, |[T_low]_{rows}|≤W_j: the residual skew inverse in
invertible coordinates has pairwise magnitude ≤1/s_i by 0≤p≤1
on the retained interval, so the same exterior determinant estimate
works, including singular values by the same fixed-frame extension.

In a fixed word split into separated clusters, retain the intra-cluster
B only. In the restricted source algebra
T_ret=exp(q_{B,intra})T_low=exp(-q_{B,inter})T.
If o clusters have odd row count, at least one variable per odd
cluster must come from T_low, because its multiplier is separately
even in each cluster. The coefficient of T_ret is exactly zero for
r<o/2. The original and T_ret differ only by finite products of one
or more inter-cluster B entries times *lower-degree original*
coefficients. If all inter-cluster distances ≥d>2M−1, write
ε=2u^-1 exp(-2Mu/L). For degree 2k the exact normalized bound is
C_k∑_{l=1}^k ε^l times the corresponding normalized absolute
original (2k−2l)-row coefficient moments, with products of explicit
row/spectator norms. No need to assume the larger W_{k−l} invoices
when actual subsets are controlled. If the displayed error is smaller than a particular inverse-polynomial
original word (e.g. all these moments are polynomially bounded,
M=floor(d/2), d≳1/a and u/(a log N)→∞), almost all of that value
must come from
exp(q_{B,intra})T_low on r≥o/2. Pointwise it is bounded there by
C_k∑_{j=0}^k K^{k−j}W_j (for the stated unit rows).
This gives a normalized source-weighted threshold on the r≥o/2
event, not a lower bound on its unweighted probability or a
physical lower bound for any such multi-cluster word. Main's original
thermal row-subset moment proof currently has its own mass interval
and does not supply the actual tuned budget. For two odd clusters
the companion uses only the vacuum average phase, a distinct and
weaker assumption in that case.

## 3. Exact cutoff comparison for centered even observables

Let μ_abs have density |P|/Z_abs, μ_v have M_v/Z_v, and
n_v=#{paired s_i<v}. Their common pure gauge factor exp(-E) is
implicit. For any bounded gauge observables F,G fixed while v is
varied, put C_μ(F,G)=E_μFG−E_μF E_μG (bilinear convention).
Also set σ=sign P and s=E_abs σ=Z/Z_abs>0. Then exactly
\[
 \log(Z_u/Z)=\log(Z_{abs}/Z)+\int_0^u E_{\mu_v}n_v\,\frac{dv}{v},
\]
\[
 C_P(F,G)-C_{\mu_u}(F,G)
 =\frac{\kappa_{3,\mathrm{abs}}(F,G,\sigma)}s
  -\frac{\operatorname{Cov}_{\mathrm{abs}}(F,\sigma)
          \operatorname{Cov}_{\mathrm{abs}}(G,\sigma)}{s^2}
  -\int_0^u\kappa_{3,\mu_v}(F,G,n_v)\,\frac{dv}{v}.
\]
The three-cumulant is the expectation of the product of the three
centered variables; C_P uses the original signed expectation.
The first equality follows by differentiating log Z_v in log v,
M_v'=M_v n_v/v a.e., then integrating and using
Z_v↓Z_abs as v↓0. On a compact v interval away from zero the
integrands are locally absolutely continuous with a uniform finite
volume bound (n_v≤n); Fubini handles pair crossings. For bounded
observables the centered integral to zero converges absolutely, as
its modulus is bounded by 8∥F∥∞∥G∥∞ times the nonnegative first
integral (centering F,G makes n_v-minus-mean equivalent to their
centered product times n_v minus the factorized term).
The second equality first compares original signed P to μ_abs
directly by expanding its two changed means, then differentiates
the covariance along v and integrates. Equivalently, at any fixed
u compare the first moments by Cov_{μ_u}(F,P/M_u)/E_{μ_u}(P/M_u).
For cutoff-dependent F,G add their covariance derivatives; no
physical mass derivative or contact subtraction is supplied.

Actual D06 application target: pair these three signed contrast terms
with the same angular/relative test and retain original contact
and volume conventions. Even covariance can match by centered
cancellation despite a non-negligible clipping excess forced
by odd propagation. No comparison to the other-seam all-AP
positive representative is implied. For H4 these are nonlocal
centered spectral-count/sign insertions to bound, not small by
local conditional gaps or a small density of low pairs. Both
nonnegative contributions to log(Z_u/Z) must be O(log N) for
polynomial clipped pressure; one need not ask for that global
budget to target H4 directly. Already on the literal flat
massless Wilson thermal field, momenta of size c u yield
≳V u^4 pairs with s≤u/2 for lattice side lengths comparable and
1/N≪u≪1. This follows directly from the Wilson dispersion
sqrt((Σ(1−cos p))²+Σsin² p) and lattice counting with the temporal
half-shift. Even though the fraction tends to zero, fieldwise
M_u/|P|≥2^(c V u^4). That is a finite actual Wilson background
check, not an averaged pressure lower or a tuned-mass claim.
