# Unchanged-criterion acceptance audit of the complete-current packet

28 November 2026 UTC. Human operator: Li Botao. Scope reviewer:
ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
Original Wilson–Majorana B08.3, Issue 149, task `cliff40-15`, PR 166.
Input commit: `a539cdbd386742764ec36ba1e963eb8bededdca7`.
Input tree: `b35ef6f10718326a06236506beaf14146032525e`.

**Decision:** the packet establishes new quantitative statements about
the complete original interacting current. It closes the previously
unproved current-energy supplier for the specified kinetic transport
constituents, and supplies actual positive current-cut curvature bounds.
It does not complete B08.3.3, B08.3.4 or B08.3.5. The accepted score
remains

\[
\boxed{2021/50=40.42.}
\]

The requested threshold `40.50` has not been reached by these results.
No new scoring subdivision, criterion change or supplier credit is
introduced.

## 1. The original target and its exact quantifiers

The original physical prescription remains

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m_N|\le1/2592,
\qquad g_N^2=K_0/\log N,
\]

\[
\delta_N(m_N)\ne0,
\qquad N\mathfrak m_N(m_N)\longrightarrow0,
\tag{1}
\]

with one fixed allowed positive `K_0`, the construction's required
cutoffs, and every prescribed physical output-coupling constraint.
The separately integrated unnormalized readouts still define

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1=Z_N^2\delta,
\qquad
\mathfrak m=P/\widehat\delta.
\tag{2}
\]

Every product in (2) is a product of separately integrated original
amplitudes. No same-field product replaces its independent histories.
All original gauge and Majorana variables, four spinor outputs, clover
leaves, cubic Ward terms, partition normalization and thermal signs are
retained.

The canonical refinement `n1/milestones/B08_refinement_1_4.md`, especially
sections 1–3, explicitly permits controlled residuals. The needed
statement is: for every positive physical precision, all sufficiently
large required cutoffs admit a regular cap mass with a smaller absolute
`N`-scaled original Ward mass, with the selection information required
by the construction. An arbitrary prescribed rate such as `1/N` is not
an extra condition. A finite prefix needs regular admissible masses;
an exact root or small limiting residual at `N=36` is not an additional
requirement of a valid residual construction.

The target does not require uniqueness, a nonzero mass slope, a physical
gap, a uniformly bounded mixing quotient, or nonvanishing of the
determinant at every cap mass. Actual regular masses satisfying (1)
are required. A theorem conditional on their existence is insufficient.

## 2. What is newly established for the actual model

The [complete short-time supplier](../integrated/complete_current_short_time_lower_bound.md)
proves, on the full physical Hilbert space and uniformly over the
original mass cap for `beta>=1`,

\[
e^{-2000N^3}\beta^{-64N^3}
\le\sum_a\|T_{\chi_a}\|_2^2\le e^{200N^3},
\]

\[
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2
=\sum_a\|T_{\chi_a}T^{-1/2}\|_2^2
\le e^{200N^3}.
\tag{3}
\]

The inverse forms have their factorized Hilbert–Schmidt domains proved
before use. The lower bound is a positive complete-source overlap. Its
electric cross term cancels by Haar integration by parts and the exact
direction support of the original magnetic clover. The source itself
is unchanged; the full occupied-state vectors are norm witnesses.

The [complete unpadded interpolation](complete_unpadded_source_energy.md)
and (3) bound the sum of both original long-time transfer-logarithm
moments by

\[
\frac{16}{5}N^3(2240+64\log\beta).
\tag{4}
\]

The original physical denominator is exactly `N^3 Z_N c_2(t)`.
The full kinematic transfer norm is retained inside the logarithm.
It is never identified with the physical top eigenvalue.

The [local Haar theorem](../current/local_haar_current_transport.md)
and [additive adjoint/score theorem](../current/complete_adjoint_bilinear_and_score.md)
then give the following bounds in the complete kinetic-centered
current state:

| Complete quantity | Proved upper bound |
|---|---|
| One-link logarithmic kinetic expectation | `2414+(2093/30) log(beta)` |
| Each of the four fundamental squared half-conjugation errors | `[12070+(2093/6) log(beta)]/beta+4/beta^2` |
| Complete adjoint absolute error form, and its full adjoint form | `2 sqrt(2[2414+(2093/30)log(beta)]/beta)+4[2414+(2093/30)log(beta)]/beta+6/beta` |
| Centered one-link Wilson score form | `[9657+(4186/15)log(beta)]/beta` |

Every original representation and every allowed coupling branch remain.
The adjoint result is an absolute or bilinear form bound; it does not
claim a squared adjoint-error bound. Multiplication by the full clover
keeps the original current denominator, without renormalization by the
possibly smaller norm of the multiplied column.

The [positive current-cut curvature theorem](complete_current_curvature_bound.md)
is in the original potential-centered presentation. It proves, for
each spatial plaquette,

\[
\frac{\displaystyle\sum_a\left\|
\left(1-\tfrac12\operatorname{tr}_2U_p\right)^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\le\frac{2417+(2093/30)\log\beta}{\beta}.
\tag{5}
\]

The complete four-leaf clover and `U_p-I_2` have normalized squared
matrix-multiplier norms bounded by twice the right side. The kinetic
Rayleigh test used for the common norm is explicitly separated from
the potential-centered source cut. Equation (5) is not a statement
about a rough-field restriction at arbitrary original-history positions.

Substitution of `beta_N=4 log(N)/K_0` makes the transport, score and
curvature error bounds tend to zero for every fixed allowed `K_0`,
uniformly over all cap masses. The [central assembly](../complete_current_transport_limit.md)
proves that simultaneous statement without an unproved energy premise.
It does not choose the masses.

Finally, the [complete readout calculation](../readout/complete_readout_determinant_bound.md)
uses the exact mixed Gram determinant of both original spinor readouts.
It replaces the earlier coefficient two by
`sqrt(1-c_1^2/c_2^2)` and provides the matching determinant-error bound.
The complete error source remains in those inequalities.

## 3. The precise physical comparison still missing

Two different source comparisons remain.

1. **The complete electric source against the complete current.** The
   original current is `chi=chi^E+chi^B`. The new positive norm lower
   bound for that sum does not bound the full electric source norm
   divided by it. The exact centered remainder contains
   `-[1/beta+partial_beta log(lambda_0)] T_(chi^E)`. Its coefficient is
   bounded by `1/beta`, but the actual electric/full-current norm ratio
   at the same thermal placement has not been controlled.
2. **The differentiated-density and ordered product sources against the
   same complete current.** The centered score multiplies local electric
   columns and also commutes with the full differentiated density/source
   coefficient. Every gauge force, coherent ordering, cubic term and
   remaining Haar derivative is retained. The complete noncommutative
   identity in the additive theorem displays these terms; it does not
   bound their source columns by the original `chi` column. Kinetic
   multiplier bounds cannot be placed into the potential-centered
   remainder without transforming the entire operator and source.

The exact coherent CAR identities preserve the distinction. For the
original one-link Haar derivative `D`, the complete canonical density
satisfies

\[
\begin{aligned}
&(F_m^{\rm can})^{-1/2}
D F_m^{\rm can}[\psi](F_m^{\rm can})^{-1/2}\\
&\quad=
\bigl((F_m^{\rm can})^{-1/2}c(F_m^{\rm can})^{1/2}\bigr)
\bigl((F_m^{\rm can})^{-1/2}(D F_m^{\rm can})
                      (F_m^{\rm can})^{-1/2}\bigr),\\
&(F_m^{\rm can})^{-1/2}
D F_m^{\rm can}[\bar\psi](F_m^{\rm can})^{-1/2}\\
&\quad=
\bigl((F_m^{\rm can})^{-1/2}(D F_m^{\rm can})
                      (F_m^{\rm can})^{-1/2}\bigr)
\bigl((F_m^{\rm can})^{1/2}c^\dagger(F_m^{\rm can})^{-1/2}\bigr).
\end{aligned}
\]

The complete Majorana assembly keeps these two different orders.
Gauge covariance gives the full identity

\[
\sum_i\bigl(L_{(x,i)}^j-R_{(x-e_i,i)}^j\bigr)F_m^{\rm can}
=\bigl[c^\dagger(x)\operatorname{ad}(T_j)c(x),F_m^{\rm can}\bigr].
\]

Its derivative uses the difference of outgoing and incoming fields.
The original electric source uses their sum, separately weighted by
the original `gamma_i`; covariance does not replace that whole source.
The already established [square-root connection](../current/sources/concurrent_complete_fermion_connection_bound.md)
is the map

\[
-\tanh\!\left(\frac{[\log F_m^{\rm can},\,\cdot\,]}4\right)
\quad\hbox{acting on}\quad
(F_m^{\rm can})^{-1/2}(D F_m^{\rm can})(F_m^{\rm can})^{-1/2}.
\]

Its kernel contains every operator commuting with the full density.
Therefore a bound on that connection cannot be inverted to bound the
unmatched density derivative. These identities specify the limitation
of the attempted replacement; they do not prove that an original
integrated cancellation is impossible. They add no primary check count.

The [readout bound](../readout/complete_readout_determinant_bound.md)
also retains the centered temporal factor

\[
\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}.
\tag{6}
\]

The energy density in (4) includes the extensive background above the
kinematic norm. It does not by itself control the transfer-energy
differences in (6). No smallness claim for the product of (6) and an
uncontrolled remainder norm is accepted.

The separate [exact original-field calculation](../integrated/curvature_only_wilson_obstruction.md)
also rules out one proposed curvature-only estimate for the spatial
Wilson source. On every original period divisible by 12, it uses the
entire static field

\[
U_{(x,1)}=\exp\!\left[
\frac{i\sigma_3}{\sqrt\beta}\cos\frac{\pi x_2}{2}\right],
\qquad U_{(x,0)}=U_{(x,2)}=U_{(x,3)}=I_2.
\]

All original plaquette deficits are at most `1/(2 beta)`, while the
four complete clover leaves give `W_s F_(12)=F_(12)`. Full spatial
summation by parts preserves the entire symbolic Majorana field and
every output spinor index:

\[
\sum_{\mathbf x,j}
\left[\gamma(F^j)(W_s\lambda)^j\right]_a
=\sum_{\mathbf x}\chi_a(x).
\]

The source coefficient norm ratio is exactly one, even as every
plaquette deficit tends to zero. The full four-spinor coefficient norm
is `8N^3 sin^2(1/sqrt(beta))`, with no omitted output row. The
[distinct analytic review](../current/curvature_only_wilson_independent_review.json)
checks its complete original-field scope. This excludes the stated
pointwise curvature-only comparison. It is not an integrated
counterexample, a determinant-sign statement, or a statement about
the probability of that field. It adds no primary check count.

After the full ordered remainder has been paid, the original leading
integrated endpoint shape and determinant admissibility must still be
proved at the actual running coupling. The alternative is a complete
direct regular-residual construction satisfying (1). The present
packet provides neither conclusion.

## 4. Analyticity and generic coupling do not fill that gap

At fixed `N`, the original unnormalized readouts are mass polynomials
with analytic coupling coefficients. The accepted local identity of
the ideals generated by `(P, widehat delta)` and by
`(widehat tau_1, widehat tau_2)` remains exact. It classifies common
zeros; it does not supply a regular numerator zero or a small residual.

The fixed-period reference determinant is strictly positive on the whole
cap, and the compact weak-coupling convergence is uniform there at each
fixed `N`. This gives a sufficiently large coupling-parameter tail with
no common real zeros for that fixed period. No supplied bound puts one
`4 log(N)/K_0` family inside all those period-dependent tails.

Analyticity alone also does not exclude a common mass factor whose real
roots enter the cap at finite coupling, or prove transversality of the
actual two mixed responses. The new positive self-source estimates do
not evaluate that signed response determinant. A generic-constant
argument requiring discrete bad-coupling sets therefore still lacks its
actual-model premise. Even complete common-zero exclusion on the cap
would not alone prove the numerator crossing or small residual.

Conversely, exclusion of every common zero at every cap mass is stronger
than the original target: it would be enough to construct the required
regular masses. This audit imposes no unnecessary global exclusion
condition on a future valid proof.

## 5. Unchanged score application

| Existing child | Available credit if fully proved | Current disposition |
|---|---:|---|
| B08.3.3 | `5/100` | Original negative-side integrated numerator signal unproved |
| B08.3.4 | `5/100` | Paired original positive-side signal on the same family unproved |
| B08.3.5 | `8/100` | Actual regular masses and complete existence/residual quantifiers unproved |

Each incomplete leaf earns zero. The already credited common-zero and
complete electric/magnetic strictness statements are not counted again.
A conditional admissibility or search theorem cannot supply the missing
`8/100`. A separately reviewed direct proof of the complete original
residual condition would discharge every remaining B08.3 child under
their existing alternative clauses, without adding new leaves.

No other inspected same-route completion gate is closed by a theorem
only about this current and these multiplier forms. The remaining
trajectory, complete-source, continuum and supersymmetry gates retain
their actual physical conclusions.

## 6. Verification, provenance and independent review

The four primary programs were independently replayed at their frozen
bytes:

| Primary verification | Declared groups | Internal assertions |
|---|---:|---:|
| Local Haar and full fundamental logarithmic transport | 6 | 387 |
| Complete physical short-time current supplier | 5 | 389 |
| Complete readout and determinant inequalities | 3 | 61 |
| Complete adjoint forms and centered score | 5 | 1371 |
| **Total** | **19** | **2208** |

The assertions include exact algebra, immutable source checks and
rigorous interval coefficient checks. They are not 2208 independent
physical theorems. Replays, imported source checks and analytic assembly
steps do not earn additional primary groups or scientific credit. The
16-state and 64-state Fock fixtures are explicitly auxiliary complete
algebra calculations. No full physical `N=36` gauge integral was evaluated.

Both repository accounting validators and `18+7=25` consistency tests
passed on the partial mirror whose 42 included source blobs match the
immutable input tree. This is accounting and provenance validation,
not certification of the mathematical claims. Post-publication GitHub
validation is a separate publication-stage result and is not asserted
by this prepublication audit.

The source supplier, local Haar result, readout result and additive
adjoint/score proof have distinct analytic reviews. The reviewer of
this audit authored the `7/4` interpolation and jointly derived the
unpadded and curvature consequences. Those authored theorems are
independently reviewed by the coordinator or `/root/ward_mass`, as
recorded in their pinned receipts. The assembly review checks their
composition and scope; it is not independent self-certification.
All reviewers are internal AI agents using ChatGPT, GPT-6 Astra Pro;
no external human referee or formal proof assistant is claimed.

The fresh PR-head check before this audit still reports the immutable
input head stated above. This packet changes no canonical acceptance,
ledger, assessment, score, physical law or pre-existing scientific file.
The exact reviewed artifacts and canonical source bytes are bound in
the companion audit receipt.
