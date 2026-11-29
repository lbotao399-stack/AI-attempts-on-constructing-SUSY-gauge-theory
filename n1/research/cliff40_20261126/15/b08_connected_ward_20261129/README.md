# Complete connected Ward pairings at the original thermal cut

29 November 2026, America/New_York. Human operator: Li Botao.
AI research and integration: ChatGPT, GPT-6 Astra Pro, `/root`,
`/root/connected_haar`, `/root/connected_thermal`, and
`/root/connected_entropy`. Distinct nonauthor AI scope review:
`/root/connected_acceptance`. The individual proofs and reviews
state their authorship separately.

Task `cliff40-15`, [Issue 149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
original Wilson--Majorana B08.3. This is an explicit stack on
[PR 166](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/166),
including input commit
[`2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2ba2f6970e4f4ab87f25911f5f1dcb94287b9151).
It is separate from [PR 206](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/206)
and imports no mass-response result from that parallel packet.

## Result and remaining estimate

The complete native electric remainder is now written as an exact
two-step temporal kernel with the full fermion-density source still
inside its Haar integral. The other proved results are an exactly
evaluated signed connected Haar pairing, a signed coupling-average
bound for the full physical beta response, and nonpositivity of the
actual current-inserted gauge functional.

**The requested direct relative bound for the native remainder at
the prescribed coupling remains unproved.** None of these results
establishes the original physical numerator signs or admissible tuned
masses. No original scored leaf is completed:

\[
\boxed{40.44+0=40.44,\qquad40.49-40.44=\frac1{20}.}
\]

The original domain remains

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad\beta\ge4,
\qquad\beta_N=4\log N.
\]

Every original separated-current column is the complete electric-plus-magnetic current,
with its original spinor indices, both coherent source orders and
both thermal arcs. In particular the denominator throughout is

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2>0,
\qquad T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B}.
\]

The current sum is formed before taking its norm. The two
electric/magnetic interference terms therefore remain.

## 1. Exact kernel of the native ordered remainder

The full derivation is in
[native_ordered_kernel_pairing.md](haar/native_ordered_kernel_pairing.md),
equations (3)--(12). In the original potential-centered frame, U and V
are the endpoint spatial gauge configurations and W is the entire
intermediate configuration integrated with normalized product Haar
measure. For the original outgoing bond e and incoming bond b, the
coefficient of the unchanged complete source
`v(W) F_m^can[lambda_b^j(x)](W)` is

\[
\begin{aligned}
\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\Bigg[T_j\Bigg\{
&V_eU_e^{-1}+U_b^{-1}V_b\\
&-\frac{I_2(\beta)}{I_1(\beta)}
\left(W_eU_e^{-1}+V_eW_e^{-1}
      +U_b^{-1}W_b+W_b^{-1}V_b\right)
\Bigg\}\Bigg].
\end{aligned}
\]

The full kernel is this coefficient times the complete source
between `K(U,W)` and `K(W,V)`, with the original endpoint factors
`(v F_m^can)(U)^(1/2)` and `(v F_m^can)(V)^(1/2)`.
Every original W link and Fock occupation remains. The incoming
and outgoing products have different SU(2) multiplication orders;
their opposite epsilon signs are included in the formula.

Full-kernel integration by parts transfers the entire differentiated
source product. It does not delete its density derivative. Placing
this whole kernel between the unchanged thermal arcs and pairing
with the complete current gives the original signed relative Ward
pairing exactly.

What remains is a bound for that signed two-step-minus-adjacent
curvature pairing divided by the displayed actual current. A
bounded scalar kernel coefficient cannot supply that bound by
itself. The complete source, interference and thermal propagation
still have to be compared at the same denominator.

## 2. An exactly evaluated connected Haar pairing

The four-dimensional Haar derivative `X_(e,j)` is the inherited
derivative under `U_e -> exp(s T_j) U_e`, with the original gluino
variables fixed. The full action is

\[
S_{\mathrm{total}}=
\beta\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^T C D_W(m)\lambda.
\]

Each four-link clover has full Haar-Laplacian eigenvalue -3, and
the two original clover supports at times zero and t are disjoint.
Consequently

\[
\sum_{e,j}X_{e,j}^2[\chi_t\chi(0)^T]
=-6\chi_t\chi(0)^T.
\]

Two exact Haar integrations by parts give

\[
\begin{aligned}
&\frac{\ell_2\!\left(\left\langle
\chi_t\chi(0)^T
\sum_{e,j}\left[(X_{e,j}S_{\mathrm{total}})^2
                    -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m\right)}{c_2(t)}\\
&\quad-\left\langle
\sum_{e,j}\left[(X_{e,j}S_{\mathrm{total}})^2
                    -X_{e,j}^2S_{\mathrm{total}}\right]
\right\rangle_m=-6.
\end{aligned}
\]

The vacuum term is exactly zero. The first derivative placement at
either source separately has coefficient -3. The full fermion
score, mixed gauge/fermion term, quartic fermion term and hopping
Hessian all remain; after the two-current source is included these
contain the complete two-, four- and six-gluino coefficients.

The temporal-link restriction has the exact interference weights

\[
EE:-3,\qquad EB:-\frac32,\qquad
BE:-\frac32,\qquad BB:0.
\]

With an explicitly supplied factor `beta^(-2)`, the modulus of
the complete global pairing is

\[
\frac6{\beta^2}\bigg|_{\beta=4\log N}
=\frac3{8(\log N)^2}\longrightarrow0.
\]

This last normalization does not identify the insertion with the
native electric remainder. The exact signed value -6 is the main
statement. See
[complete_connected_haar_pairing.md](haar/complete_connected_haar_pairing.md)
and its
[distinct analytic review](thermal/review_complete_connected_haar_pairing.md).

## 3. Signed average of the full physical beta response

The original spinor readout is
`ell_2(G)=tr(C gamma_0 G)`. With mass and period fixed during the
coupling integral, the full physical response obeys

\[
\begin{aligned}
\left|\frac1{6N^4\sqrt\beta}
\int_\beta^{\beta+\sqrt\beta}\left[
\frac{\ell_2\!\left(\left\langle
\chi_t\chi(0)^T\sum_p(1-\tfrac12\operatorname{tr}U_p)
\right\rangle_m\right)}{c_2(t)}
-\left\langle\sum_p(1-\tfrac12\operatorname{tr}U_p)\right\rangle_m
\right]d\beta'\right|\\
\le\frac{(2^{43}+2^7)
[1+\log(1+\beta+\sqrt\beta)]}{6\sqrt\beta}.
\end{aligned}
\]

Every expectation inside the integral is evaluated at the same
physical coupling beta-prime. The absolute value is outside the
integral. At the requested lower endpoint its right side is

\[
\frac{(2^{43}+2^7)
[1+\log(1+4\log N+2\sqrt{\log N})]}
{12\sqrt{\log N}}\longrightarrow0.
\]

The relative width of this coupling interval is exactly
`1/(2 sqrt(log N))`. The proof also gives the corresponding
average on `[beta,2 beta]`. It uses the exact full beta-response
identity and an explicit logarithmic envelope for the same
complete current, including its physical partition.

This bounds a signed average, not the integrand at `beta_N`, and
not the isolated same-bond kinetic tangent. All source, magnetic,
cross-bond, outer-half-power, two-arc and partition responses in
the common beta derivative remain. See
[signed_connected_beta_average.md](thermal/signed_connected_beta_average.md)
and its
[distinct analytic review](haar/review_signed_connected_beta_average.md).

## 4. The actual current-weighted gauge functional has both signs

At mass zero and every original period, explicit original compact
fields give opposite signs of the complete conditional current.
The full inverse remainder and unrestricted full-link neighborhood
estimates have exact constants

\[
\frac{18}{575},\qquad\frac{72}{575},\qquad\frac{19}{64},
\qquad
\frac{1078}{575}-\frac{19}{64}
=\frac{58067}{36800}>\frac32.
\]

The construction retains the full determinant and both
antiperiodic temporal images. The open neighborhoods allow every
original link to vary, including nonzero electric terms and both
interference terms. The original oriented Pfaffian is strictly
positive there. The complete unnormalized two-current coefficient
therefore has both signs on sets of positive product Haar measure.

There is a smooth nonnegative gauge multiplier f, defined in
the proof as a smooth function of that exact unnormalized
current coefficient, for which

\[
\frac{\ell_2(\langle\chi_t\chi(0)^T f^2\rangle_0)}{c_2(t)}
-\left[
\frac{\ell_2(\langle\chi_t\chi(0)^T f\rangle_0)}{c_2(t)}
\right]^2<0.
\]

Thus positivity of the total current normalization does not make
its gauge functional a positive probability measure. A classical
entropy or nonnegative-variance argument cannot simply be applied
to it. This is an actual integrated signed-functional statement;
it is not a sign claim for the particular Wilson score or native
remainder. See
[actual_signed_current_functional.md](entropy/actual_signed_current_functional.md)
and its
[distinct nonauthor review](reviews/entropy_nonauthor_review.md).

## Acceptance, verification and handoff

The [whole-packet review](reviews/distinct_acceptance_review.md)
applies the original acceptance statements and all their
allowed alternatives. B08.3.3 and B08.3.4 require strict signs of
the complete physical numerator on the original declared sides;
B08.3.5 requires actual admissible masses or the stated controlled
residual construction on the original family. Those results remain
open. The existing B08.3.6 current-normalization supplier has
already been credited and is not scored again here.

The exact finite check groups, executed commands, frozen proof and
review hashes, and immutable imported sources are recorded in
[verification_receipt.json](verification_receipt.json),
[verification_manifest.json](verification_manifest.json), and
[source_registry.json](source_registry.json). The packet verifier
replays the declared scripts; it does not certify an analytic
proof or infer a score from passing checks. Distinct AI replays
are not counted as new groups. Hosted coordination checks only
test bookkeeping and provenance.

The full interacting `N=36` compact gauge integral was not
executed. No new tuned mass sequence satisfying both
`delta_N(m_N) != 0` and `N mathfrak m_N -> 0` is constructed;
the inherited conditioning results remain in force. The ledger, criteria, weights,
assessment files, PR 166 head and PR 206 branch are unchanged.
New work belongs only to this packet, its dedicated replay
workflow and an append-only signed discussion entry.

The next mathematical step is the same concrete missing estimate:
control the entire kernel in section 1 inside the original
signed thermal pairing, relative to the full current denominator,
at `beta_N=4 log N`, with both arcs and interference retained.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.
