# B08: singular-safe ordered source formula, and one-factorization corank two

Source: #53 e0e4f72639e84002fb0f0be4a149721ce29d8c09. See
wilson/signed_window/critical_mass_true_ward_mass_anchor.md L18–35
(undivided polynomial and complementary source), and
arbitrary_time_signed_cofactor.md L3–8,17–22 (complete original cofactors,
including kernel strata). These are under n1/research/october_ym_majorana_20261124.
The production sampler in wilson/ward_ensemble/bounded_ward.py L12–39,68–76,
101–107 currently requires finite inverse marks/log Pf and sign ±1.

Let K be the even-dimensional complex skew matrix C D_W, with n skew pairs,
and let R=[r1,r2] be the transposed source rows, in native order. Use this
exact border convention:
 Q_R = Pf([[K,R],[-R^T,0]]) / Pf(C).
With one-index coordinate labels, the coefficient of r1_i r2_j-r1_j r2_i
for i<j is (-1)^(i+j) Pf(K deleted at i,j)/Pf(C). In the invertible stratum
this equals (Pf(K)/Pf(C)) (R^T K^-1 R)_{12}. Both the border and the minors
are polynomials, unlike the inverse product.

Assume EXACT corank two. Pick an orthonormal N=(n1,n2) spanning ker K and
an orthonormal complement E; U=[E,N]. Even for complex matrices, use
transpose in the congruence: U^T K U = diag(K_c,0_2), K_c=E^T K E
invertible. No complex conjugate is permitted in the source contraction.
The Pfaffian under congruence acquires det(U). Eliminating K_c by
determinant-one block triangular congruence does not affect the two null
source rows. Regardless of the induced source-source 2x2 block L, the
remaining Pf([[0_2,N^T R],[-R^T N,L]]) equals -det(N^T R). Thus
 Q_R = -det(U)^(-1) [Pf(K_c)/Pf(C)] det(N^T R).
Changing the null basis by V and the complement by W multiplies their
factors by det(V), det(W), respectively, and det(U) by both; the full
answer is invariant. It is wrong to drop det(U) unless its value is known
or fixed by construction. At corank >=4 all degree-two source borders
vanish, since two sources cannot pair all null directions (equivalently
the deleted principal minors all vanish).

Consequently all native linear combinations of two-row marks share a
single normalization coefficient and a 2x2 source projection for each
term. This replaces one Pfaffian per mark with one reduced Pfaffian per
(field,mass), plus cheap projections. The normalized coordinates satisfy
|det(N^T R)| <= ||r1 wedge r2|| <= ||r1|| ||r2|| (N^T is the adjoint of
bar(N), so an exterior contraction). The cofactor comass is exactly
|Pf(K_c)/Pf(C)|, attained for R=bar(N). Under charge normalization with
|Pf(C)|=1, this coefficient is the product of the n-1 nonzero paired
singular amplitudes of K, bounded above by ||K||^(n-1). This remains a
bound, not an absolute lower gap or an ensemble sign statement.

Orientation-preserving construction: a plane containing x=(a,b) != 0 has
G=1/sqrt(|a|²+|b|²) [[a,-conj(b)],[b,conj(a)]], determinant 1 and G* x =
(sqrt(|a|²+|b|²),0). Extend by the identity and repeat G* on adjacent
components (skip an exact zero pair), to bring normalized null basis
vectors to coordinate axes using positive real norm, never an inferred
Pfaffian sign. For the second vector act only on the orthogonal remaining
coordinate complement; move the two null axes to the last two positions
by a known even permutation, or compensate any permutation exactly.
Reversing the product gives U as required; if a phase of a prescribed
basis was changed, the phase is already tracked by the final projected
R. Alternatively complete with arbitrary U and compute its determinant,
or absorb its inverse phase into one complement column (if n>1).

The rank assumption cannot be inferred from a small floating pivot,
residual or approximate null vectors. Require an exact null/rank identity
with invertible complement (or a sufficiently rigorous direct enclosure
of the original polynomial that does not claim exact rank). For known
corank two evaluate the single complex Pfaffian with tracked phase or
exact skew elimination, not sqrt(det) with a guessed sign. For unknown
rank retain a general polynomial-minor fallback.

Use Q_m0=P_m and all Q_mj unnormalized. The original W is
sum_m max_j |Q_mj|, and the sampler marks are Q_mj/W wherever W>0.
Nonzero marks at Pf zero cannot be zeroed, and a nonzero W proposal cannot
be rejected merely for having a singular mass member. Haar-null exact
zero sets for fixed real masses do not guarantee finite, stable proposal
arithmetic, especially for near zeros and deterministic regression
fixtures. This note makes no allegation of historical sampling bias and
requires no production change or solver run.
