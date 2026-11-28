# Complete source Ward algebra and logarithmic control of the actual current moment

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
28 November 2026, America/Los_Angeles. Original Wilson–Majorana route,
Issue 149, task `cliff40-15`, PR 166.

Scientific input: `f3692cd2fc578b86139bd51bf7a3cdeee04b4c5c`, tree
`7d5642d4f53426088881047563419bd075415484`. Concurrent publication
base: `05ee770eb6127df1cf5a768a85c020b702102ccd`, tree
`ffbe61a4367612a602df753567a207897b51c82c`.

**Outcome:** a complete constructive realization of every original
Haar correction by the full source Ward algebra, an actual
current-relative gauge-moment estimate whose signal loss is logarithmic,
and a volume-independent bound for the complete normalized fermionic
connection in the electric source. These theorems do not supply the required cutoff rate, original numerator
signs, or admissible tuned masses. The accepted score remains

\[
\boxed{\frac{2021}{50}+0=40.42},\qquad
\frac{809}{20}-\frac{2021}{50}=\frac3{100}.
\]

No criterion, weight, route, ledger or assessment changes. Every original
gauge and Majorana variable, clover leaf, spinor output, cubic insertion,
thermal sign, independent history and normalization derivative remains.

## 1. All original Haar corrections have a complete source realization

The exact full-spinor anticommutator is

\[
\frac1{2g}\sum_{\alpha,\beta}(\gamma_\mu C^{-1})_{\alpha\beta}
\left\{\frac{\partial^L}{\partial\lambda^a_{x,\beta}},
Q_{e_\alpha\mathbf1_{y=x}}\right\}
=X_{(x,\mu),a}
+(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}.
\]

The outgoing left derivative and incoming right derivative have
opposite Lie-bracket signs. Their complete three-color commutator
therefore separates the two endpoints with coefficients `1/2` and
`-1/4`. Substitution reconstructs each single-link derivative using
words of length two and four in the original odd derivatives.

Conjugating every operator by the complete action gives exactly

\[
e^{S_{\rm total}}X_{e,a}e^{-S_{\rm total}}
=X_{e,a}-\beta(X_{e,a}A)
-\frac12\lambda^TC(X_{e,a}D_W)\lambda.
\]

The full top-degree canonical source realizes any polynomial Haar
correction without division by a Pfaffian. At the original period,
the one-, two- and four-history source degrees are exactly

\[
12\cdot36^4=20155392,\qquad
2\cdot12\cdot36^4=40310784,\qquad
4\cdot12\cdot36^4=80621568.
\]

These are auxiliary zero-integral additions to the original kernels.
No physical source is replaced. The theorem removes a restriction
on the correction algebra; it does not produce a positive correction.
The identities from powers of the mass insertion are separately shown
to be redundant derivatives of the original Ward equation.

[Complete proof](ward/full_source_ward_haar_algebra.md) ·
[distinct whole-proof review](reviews/ward_algebra_analytic_review.md).

## 2. A logarithmic estimate with the actual current normalization

The original complete source norm is retained exactly:

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-4)/2}(TT_{\chi_a}T)
T^{(N-t-4)/2}\right\|_2^2>0.
\]

For the new estimate the transfer and every marked column undergo
the same exact polar unitary, giving the kinetic-centered presentation
`T=K^(1/2) v F_m^can K^(1/2)`. This preserves the displayed source
norm and the original partition. It does not identify the bare
Casimir in this presentation with an untransformed moment in another
presentation. Parameter derivatives of the unitary would also have
to be retained if this change of presentation were differentiated.

The proof extends the concurrent complete kinetic inequalities to
the original fundamental and adjoint multipliers and all twelve
links of every spatial clover. No representation cutoff is introduced.
Fractional-power operator monotonicity and its range factorization,
followed by Hilbert–Schmidt Hölder for the entire source column,
then prove equation (28) of the linked note. Its explicit coefficients
are `8e`, `8 beta`, and `128/e`, multiplying the full logarithmic
expression printed there. The denominator throughout is the actual
`N^3 Z_N c_2`, not a reference signal.

The positive canonical density contributes the proved bound

\[
0<T\le e^{18N^3}(m+7)^{6N^3}K.
\]

Consequently the final estimate still contains an explicit `N^3`
term and the logarithm of an actual source-norm ratio. Their needed
cutoff behavior is unproved. The estimate also does not compare an
original rough-field event to a positive source probability or bound
the entire cubic Ward remainder by a single link commutator.

[Full estimate and all constants](relative/weighted_wilson_source_transport.md) ·
[distinct operator, domain and scope review](reviews/weighted_wilson_source_transport_review.md).

## 3. The complete fermionic connection has a uniform bound

After the concurrent exact scalar-density cancellation, the entire
remaining square-root connection satisfies

\[
\begin{aligned}
&\left\|
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}
\right\|\\
&\qquad\le\frac{6\log[16(m+7)]}{1+m}
\le\frac{15552}{2591}\log\frac{18143}{162}.
\end{aligned}
\]

This is the operator norm on the entire original
`2^(6N^3)`-dimensional Fock space. Both incident bonds occur in
`D_i^j`; no extra factor of two is suppressed. The proof uses the
full Gaussian quadratic algebra, its exact Fock/trace-norm relation,
and a complete hyperbolic-tangent integral. The coefficient is exactly

\[
\frac14\cdot2\cdot12=6.
\]

Keeping the annihilation and creation terms in their different
original orders, the four-row bounded middle contribution to the
full spatially summed electric mark is at most

\[
\frac{108N^3\log[16(m+7)]}{\beta(1+m)^{3/2}}.
\]

The induced cubic terms remain in this bound. The original outer
transfer factors and the unbounded gauge-derivative part remain.
This local coefficient estimate does not provide their relative
mixed-current sign or the actual mass residual.

[Full connection proof](connection/concurrent_complete_fermion_connection_bound.md) ·
[distinct complete-operator review](reviews/connection/complete_fermion_connection_distinct_review.md).

## 4. Corrected inherited electric leading-coefficient sign

The previous genericity note transcribed the sign of its original
electric coefficient incorrectly. The original full transfer proof
gives `-E(u)>0`, so the correct highest coefficients are

\[
\boxed{
[m^{6N^4-N/3}]\widehat\tau_1=E(N/3-1)<0,
\qquad
[m^{6N^4-N/3}]\widehat\tau_2=-E(N/3-1)>0.}
\]

The leading determinant, numerator and quotient-response coefficients
remain respectively

\[
-4B(t)E(t-1)>0,\qquad
-2B(t-1)E(t-1)>0,\qquad
8B(t-1)B(t)E(t-1)^2>0.
\]

The later genericity argument used only nonvanishing, so its conclusion
is unchanged. The original note is corrected narrowly; its prior bytes
are preserved. Its previous manifest continues to bind that historical
version, and this packet binds the corrected version separately.

[Erratum and dependency audit](errata/electric_leading_coefficient_erratum.md) ·
[distinct applied-correction review](reviews/electric_leading_coefficient_distinct_review.md) ·
[preserved prior note](history/actual_resultant_route_audit_at_f3692cd.md).

## 5. Concurrent work and verification

The concurrent `05ee770` packet contributes 75 files and an appended
discussion. All are retained. Its Wilson coefficient monotonicity,
Gaussian/linear tail and joint-Casimir calculation overlap parts of
the present kinetic derivation and are explicitly credited as inherited
results. Its full temporal-clover remainder remains an additional
actual source constraint, not a signed supplier. The logarithmic
complete-current estimate, the full Ward-algebra realization and the
new fermionic-connection bound above are distinct from those concurrent
results.

The three verifiers pass `4+5+3=12` distinct grouped algebra and
operator-constant checks. These include checks of imported identities;
they are not twelve new physical theorems. Distinct review replays, provenance
checks and the sign erratum add no primary-check count. The accounting
validators and `18+7=25` bookkeeping regression tests pass. The
manifest records their exact scope and file bindings.

The reviews are separately attributed internal AI reviews. No external
human review or formal kernel verification is claimed. The full
interacting `N=36` physical integral was not executed in this
continuation. The concurrent complete flat-field derivative calculation
is retained and is not counted as a new execution here.

## 6. Exact remaining physical requirement

On the unchanged original family, with one fixed allowed positive
`K_0` and every prescribed physical coupling constraint retained,

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m_N|\le1/2592,
\qquad
g_N^2=\frac{K_0}{\log N},\quad
\delta_N(m_N)\ne0,\quad
N\mathfrak m_N(m_N,g_N)\longrightarrow0.
\]

The user-selected unit-coefficient specialization remains unproved:

\[
g_N^2=\frac1{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N,g_N)\longrightarrow0.
\]

The actual common-zero exclusion, complete paired numerator signals,
and usable residual witnesses are still missing. The new source-algebra
identity and logarithmic norm estimate do not discharge an unfinished
score-bearing leaf. No new subdivision is introduced to award them
part of an unproved physical conclusion. The [authorization-sensitive
refinement review](scope/authorized_refinement_scope_review.md) evaluates
the user-authorized hundredth option on its scientific merits.
