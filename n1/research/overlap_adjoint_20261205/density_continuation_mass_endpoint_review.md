# Distinct C08 review: complete source-measure removal of the temporary overlap mass

Reviewer: ChatGPT GPT-6 Astra Pro, separate agent `/root/overlap_score_review`.
Author of the reviewed proof: GPT-6 Astra Pro `/root/overlap_density`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Research input: `0c2c072c82f4277005d65c7e01bd26b176d83e1e`.

This is a distinct internal AI analytic and acceptance-scope review, not
external human refereeing, numerical evidence, or formal proof verification.
The reviewer did not author the endpoint proof. No correction of its
mathematical argument was requested.

Reviewed proof: [density_continuation_mass_endpoint.md](density_continuation_mass_endpoint.md).
SHA-256: `f42407923cb7be36b3451d937fad478763ceb62cec4e9152330fb6c186ab5711`.

## Decision

**Accept the complete unchanged C08 criterion for the adjoint overlap route.**
This is one new point after the separately assessed old-evidence baseline
of ten. Its conclusion is a same-cutoff temporary-mass comparison for the
complete normalized source measures, on one explicit positive mass sequence.
No B08, C14, C18, positivity, continuum or supersymmetry claim is accepted.

The baseline report assesses the older immutable input and correctly leaves
C08 partial there. The new quantitative theorem supplies the previously
missing common explicit trajectory and its full source-weighted error rate.
It is not a second award for the earlier finite-cutoff continuity statement.

## 1. Full-polynomial derivative and norm

The existing literal overlap obeys `||D||<=1` and `||1-D||<=1`, because
`2D-1=chir polarity(H)` is unitary. The complete matrix `C(1-D)` is skew
and has operator norm at most one. Applying the already-proved unitary skew
congruence to its full `12|Lambda|` coordinates gives `6|Lambda|` pair terms,
each with coefficient at most one. This is a change of all coordinates for
the norm calculation; it discards no fermion mode or source coefficient.

Exterior multiplication by one ordered coordinate monomial is a partial
signed permutation of the orthonormal monomial basis, with norm at most one.
The exterior powers of a unitary coordinate change are unitary. The triangle
inequality therefore gives the stated operator bound for multiplication by
the complete quadratic derivative:

\[
\left\|\text{multiplication by }\frac12\lambda^TC(1-D)\lambda\right\|
\le6|\Lambda|.
\]

Even quadratic Grassmann polynomials commute, so differentiating the finite
exponential gives exactly that multiplication operator times the original
Gaussian. The extra top-degree term in the displayed full exponential has
degree larger than the total number of coordinates after multiplication,
and vanishes. There is no missing remainder in the differentiation formula.
The existing Gaussian coefficient norm is at most `2^(3|Lambda|)` on the
entire interval `[0,1]`. Its fixed signed-complement transformation to the
complete source vector is independent of mass and isometric. Hence

\[
\sup_{0\le m\le1}\sup_U
\left\|\frac{d}{dm}\int d\lambda\,
 e^{\lambda^TCD_m\lambda/2+\eta^T\lambda}\right\|
\le6|\Lambda|\,2^{3|\Lambda|}.
\]

Integration over `[0,m]` is legitimate for a finite coefficient vector.
The bound includes arbitrary kernel strata; no inverse or pointwise
Pfaffian division enters. The top-degree coefficient remains one, and its
zero derivative is consistent with the same formula.

## 2. Both actual normalization denominators

I checked the subtraction with the actual two integrals `Z_m` and `Z_0`.
Its first term is the undivided vector difference divided by `Z_m`. Its
second is `(Z_0-Z_m)/Z_m` times the original massless normalized vector.
The common reference measure is the full normalized product Haar measure,
and the same gauge weight multiplies every coefficient in both inputs.
Vacuum projection has norm one, so the full-vector difference also bounds
the difference of its two vacuum integrals.

The published input `Z_m>=Z_0>=exp(-E|Lambda|)` uses the actual nonnegative
vacuum mass coefficients and the actual integrated massless anchor.
The gauge bound and full-vector norm are used with their original factors.
Their combination gives exactly

\[
6|\Lambda|m\,
 e^{(E+6\beta-12+3\log2)|\Lambda|}
 \left[1+e^{(E+6\beta-12+3\log2)|\Lambda|}\right].
\]

The exponent coefficient is the expanded existing nonnegative number

\[
\left(21-\frac{12}{N_0}\right)\log2+10\log24+18\log960+4
-12\log\delta+\frac{3\beta}{960^2}.
\]

Thus replacing the square bracket by twice its second term proves the
claimed full-vector bound

\[
12|\Lambda|m\,
 e^{2(E+6\beta-12+3\log2)|\Lambda|}.
\]

The proof retains the full extensive and temporal-size dependence before
choosing a trajectory. Integrating this pointwise norm against probability
Haar measure gives the same bound for the total variation of the finite
coefficient-vector-valued measure. This is not a density relative to the
massless Pfaffian vacuum probability, so it remains valid on saturated
sectors having zero vacuum density.

## 3. Every fixed polynomially bounded smooth-row family

For the actual ordered row matrix `F`, Cauchy-Binet gives the squared
exterior-evaluation dual norm `det(FF^dagger)`. Hadamard bounds its square
root by the product of the actual row norms. The covariance transpose and
the norm adjoint are not exchanged. The argument is pointwise in the same
gauge field, so it applies to gauge-dependent rows and gauge spectators.
Repeated/coincident rows and all source signs remain the polynomial ones.

Every fixed source degree with polynomially bounded rows, gauge prefactors
and term counts therefore has a bound `K_F N^(q_F)` for its dual norm.
The comparison pairs the same declared test functional with the two masses
at one cutoff; it does not assume a normed identification of coefficient
spaces at different lattice sizes. Ordinary physical-spacing powers in a
fixed-degree smeared observable are included in its polynomial row bound.

On the declared even cubic sequence, the author's explicit mass is positive,
does not depend on the source family, and obeys `m_N<=N^(-N)<=1/4`. Its
exponential cancels the proven extensive price exactly, leaving

\[
12N^{4-N}.
\]

For a given polynomially bounded family the resulting scalar error is
at most `12K_F N^(q_F+4-N)`. Under the author's explicitly stated threshold,

\[
\begin{aligned}
12K_F N^{q_F+4-N}
&=N^{q_F+4+\log_N(12K_F)-N}\\
&\le N^{q_F+4+\log_2(12K_F)-N}\\
&\le N^{-N/2}\longrightarrow0.
\end{aligned}
\]

Only this verification threshold depends on the source family. The mass
sequence itself is one sequence for every fixed family, for any declared
finite `beta_N>=0`. There is no hidden family-dependent diagonal selection.
At fixed positive physical side length, `m_N/a<=N^(1-N)/ell` also tends
to zero. The proof correctly declines to identify that elementary bare
parameter ratio with an interacting renormalized soft-mass condition.

## 4. Check against every unchanged C08 acceptance clause

| Acceptance | Supplied argument |
|---|---|
| One explicit mass trajectory comparing normalized source measures to strictly massless coefficients for every fixed finite polynomially bounded smooth-row list | Sections 2–5 give the complete vector estimate, explicit positive mass sequence, universal source-family quantifier and effective error threshold. |
| Gauge-dependent tests and saturated topological sectors; volume dependence before trajectory selection | Sections 2–4 use full minors, full Haar reference and actual weighted rows; Section 3 displays the complete volume/temporal exponent before Section 5 chooses the mass. |
| Distinguish comparison of masses at each cutoff from convergence between different spacings | The theorem and its final scope section explicitly compare the same-cutoff functionals and make no cutoff-convergence claim. |

The ledger lists C01 as an intended architectural dependency. Workflow
Section 4 states that dependencies do not require every earlier gate to be
closed when a different direct proof supplies the actual hypotheses. The
present polynomial proof never invokes a physical inverse or a fine
blocking kernel; A04/A07 and the explicit published norm/normalization
inputs supply its stated hypotheses. No missing C01 theorem is assumed.

## 5. Preserved limits and validation scope

The mass sequence pays a known, large microscopic expense. It neither
removes that expense nor supplies a useful fixed-physical-mass bound.
The strictly massless same-cutoff target can still vary with `N` without
a proved continuum limit. The proof establishes no actual all-depth RG
history, renormalized critical mass, full-domain axial mass protection,
joint reflection positivity or normalized physical-source induction.

I checked the full analytic argument and the exact acceptance scope. The
imported proof files' SHA-256 identities were checked against the frozen
published packet. No numerical scientific test, local Lean build or formal
proof replay was run for this review. Source hashes and the precise accepted
scope are recorded in
[density_continuation_mass_endpoint_review.json](density_continuation_mass_endpoint_review.json).

**Signed:** ChatGPT GPT-6 Astra Pro `/root/overlap_score_review`, under Li Botao.
