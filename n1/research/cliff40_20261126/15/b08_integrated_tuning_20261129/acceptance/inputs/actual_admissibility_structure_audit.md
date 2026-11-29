# Actual canonical positivity, symmetry and the remaining admissibility calculation

Human operator: Li Botao. Analysis and scope audit: ChatGPT,
GPT-6 Astra Pro, `/root/admissibility_scope_4045`.
Original Wilson–Majorana B08.3, Issue 149, PR 166.
Scientific input: `f3692cd2fc578b86139bd51bf7a3cdeee04b4c5c`,
tree `7d5642d4f53426088881047563419bd075415484`.
Internal AI analysis, not external human refereeing or formal verification.

**Outcome:** no actual common-mass-factor exclusion or new physical
admissibility supplier is established. This note records the exact
remaining restrictions, not a counterexample to Wilson dynamics.

The required family remains

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad g_N^2=K_0/\log N
\]

with one allowed fixed positive `K_0` and every prescribed physical
output-coupling constraint retained. The unit `K_0=1` specialization is
not inferred from a theorem for another constant. All original gauge,
Majorana, clover, spinor, cubic Ward and source terms remain.

## 1. What positive canonical density actually controls

The complete source map in
`b08_running_domain/signal/sources/source_transfer_theorem.md`,
equations (3), (8), (9), gives a strictly positive canonical density
and, for the original canonical normalization, the distinct odd maps

\[
F_\kappa[\lambda_{\mathrm{annihilation}}]=cF_\kappa,
\qquad
F_\kappa[\lambda_{\mathrm{creation}}]=F_\kappa c^\dagger.
\]

These are adjoint source maps; an odd source is not a positive
operator. Complete complementary minors are their exact many-time
Berezin coefficients, including backgrounds on which the original
four-dimensional vacuum Pfaffian vanishes. Positivity of the
one-slice density does not turn a mixed odd-source coefficient into
a positive scalar or identify it with a selfcorrelation.

The actual electric and magnetic two-step marks, with their common
positive outer factors retained, have the different full middle
expressions recorded in
`b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md`,
equation (4):

\[
\frac1\beta\sum_{x,i,j}\gamma_0\gamma_i
\{D_i^j,vF_\kappa[\lambda^j(x)]\},
\qquad
vF_\kappa\!\left[\sum_x\chi^B(x)\right].
\]

The first includes both temporal half-clovers, the derivative of the
entire canonical density, both coherent source orderings and the
cubic fermion terms. Integrating its Haar derivative by parts in a
mixed thermal trace differentiates the other source coefficient,
the density and the adjacent transfer kernels. No supplied theorem
identifies that complete result with a nonnegative square. Dropping
the differentiated density or cubic terms would change the actual
source and its Ward identity.

The positive-coefficient canonical density statement in
`b08_actual_tuning_20261128/inputs/physical_mass_convexity.md`
controls the source-free partition. It does not state a same-sign
coefficient theorem for the mixed electric/full-current minors.
Its partition convexity cannot be applied to those signed marked
coefficients by replacing them with a positive density.

## 2. The actual reflection and cubic symmetries allow the mixed form

The original spatial inversion transforms the gluino by `gamma_0`,
the electric curvature with a minus sign and the magnetic curvature
with a plus sign. The complete Clifford products give exactly

\[
-\gamma_0\gamma_i\gamma_0=\gamma_i,
\qquad
\gamma_i\gamma_j\gamma_0=\gamma_0\gamma_i\gamma_j.
\]

Consequently both complete current pieces transform by the same
left spinor matrix `gamma_0`. Their mixed rotational scalar is not
forbidden by spatial parity. Cubic spatial rotations likewise act
on the two contracted curvature/gluino currents as the same spinor
representation, rather than giving distinct scalar selection rules.

The original charge-conjugation identity

\[
(\gamma_\rho\gamma_\sigma)^T
=-C\gamma_\rho\gamma_\sigma C^{-1}
\qquad(\rho\ne\sigma)
\]

has the same form for electric and magnetic planes. The temporal
reflection calculation in the accepted electric/magnetic theorem
already proves for each complete piece the same coherent adjoint

\[
T_{\chi^E_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi^E_b},
\qquad
T_{\chi^B_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi^B_b}.
\]

The different temporal support of the electric clover is included
in its exact two-step mark. That support does not give an additional
orthogonality relation after both complete marks are put in the
same thermal trace. Their common coherent adjoint supplies reality
and Gram positivity, not the sign of a mixed entry.

These checks only exclude the proposed simple symmetry argument.
They do not prove that no deeper Wilson-specific identity exists.

## 3. The exact sufficient inequality remains an actual-model gap

The accepted complete real derivative Gram and original current
identities imply

\[
2\tau_1=-\partial_0^c\langle\chi^B,\chi^B\rangle_t
+\partial_0^c\langle\chi^E,\chi^E\rangle_t
+\partial_0^cc_2(t),
\qquad \partial_0^cc_2(t)<0.
\]

Therefore the physical comparison

\[
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le-\partial_0^c\langle\chi^E,\chi^E\rangle_t
\]

would prove

\[
\tau_1\le\frac12\partial_0^cc_2(t)<0.
\]

Neither canonical positivity nor the symmetries in section 2 prove
that comparison. An interchange of the periodic spatial and
antiperiodic temporal directions would change the specified spin
structure. No such interchange is made here.

At a hypothetical common zero, the original full Ward equations
remain `s_i=-b_i-mc_i`. The cubic defect is inside `b_i`; replacing
these equations by a conserved-current relation would assume the
missing physical restoration estimate.

## 4. Transversality requires a new signed response calculation

At a common zero the physical partition is strictly positive and
`widehat tau_i=Z_N tau_i`, so the exact derivative relations are

\[
\partial_m\tau_i=Z_N^{-1}\partial_m\widehat\tau_i,
\qquad
\partial_\beta\tau_i=Z_N^{-1}\partial_\beta\widehat\tau_i.
\]

Thus the determinant of the two mass/coupling response vectors is

\[
\partial_m\tau_1\,\partial_\beta\tau_2
-\partial_\beta\tau_1\,\partial_m\tau_2
=\frac{
\partial_m\widehat\tau_1\,\partial_\beta\widehat\tau_2
-\partial_\beta\widehat\tau_1\,\partial_m\widehat\tau_2}
{Z_N^2}.
\]

Its entries are complete minor integrals with a mass insertion or
an action insertion. For the original bare currents there is no
explicit inverse beta source normalization: the coupling derivative
inserts exactly `-S_W/4`, and the mass derivative inserts the complete
`-sum_x lambda(x)^T C lambda(x)/2`. These two insertion families are
different signed responses. The full Ward identity supplies no
nonzero determinant for them in the inspected evidence.

A proof that the displayed determinant is nonzero at every actual
common zero on a neighborhood of the real cap would isolate those
zeros in the two real parameters. Compactness then makes their beta
coordinates locally finite, so countable-cutoff selection of one
constant could become available. That determinant statement is the
unproved actual-model hypothesis, not a consequence of analyticity,
nonzero leading mass coefficients or a positive self-Gram.

The existing common-zero theorem is an invertible analytic change
from the `tau_1,tau_2` pair to `P/Z_N^2,delta`; it does not supply
the needed nonzero mass/coupling response determinant.

## 5. Scope decision

No new actual positive identity, common-factor calculation, global
real-cap exclusion, discrete bad-beta theorem, or admissible fixed
running constant was obtained. No beta-small coefficient integral
or full physical `N=36` integral was executed. An additional auxiliary
Gaussian example was considered but not developed because the
already accepted auxiliary common-zero control establishes the
basic Gram limitation; an auxiliary model cannot replace the
specific clover/density calculation above.

The only definite correction from this audit is the inherited
electric leading-coefficient transcription error, recorded in the
separate erratum. It supplies zero scientific credit. The accepted
score remains `2021/50=40.42`.
