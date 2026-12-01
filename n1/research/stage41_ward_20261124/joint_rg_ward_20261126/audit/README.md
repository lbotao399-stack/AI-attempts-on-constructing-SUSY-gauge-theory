# Joint renormalization-group / Ward supplier audit

26 November 2026. Human operator: Li Botao. Read-only source audit by
ChatGPT, GPT-6 Astra Pro, agent `/root/repo_audit`.
This is an internal AI scope assessment, not an external referee report.
It does not award milestone credit.

**Task:** bounded audit for W5 / cliff40-09 / cliff40-10 and its
cliff40-13 physical Ward interface; Wilson–Majorana route, C15/C17/B08.
The live issues [119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119),
[143](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/143),
[144](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/144),
and [147](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/147)
were read on this date; all were open. No ownership or external state was changed.

## 1. Pinned findings

| Input | Exact revision | What it supplies | What it does not supply |
|---|---|---|---|
| Main | `aac65b7e7e20d09d761487254c62fb962c06301c` | Complete source identities; actual first compact quartic theorem; conditional all-degree fermion and gauge connected bounds | A closed interacting multiscale input class |
| PR53 | `dd8b8f0bfa02826bef7d94f874f9f5609e1be24b` | Actual first-step quadratic and mass response; partial physical Ward-force bounds; newest pure-Wilson shooting estimate | Supersymmetric fixed-output mass transversality or full marked gauge cumulants |
| PR158 | `9e1e1902bcf11ccf742f343225146f2ba6a837b8` | Exact same-law mixed response and derivative at fixed output coupling, including contacts | The relative residual bound or coordinate-matching estimates |
| PR160 | `8adcec023a7c4c5fedcd2550908bc58148dd5afc` | Bare collar inverse and exact support/normalization interfaces | The actual interacting conditional source-stable chart and its numerical activity prices |

All 20 pinned source files in [source_manifest.json](source_manifest.json)
were verified against their exact Git blob SHA-1 and byte counts.
[source_receipt.json](source_receipt.json) records those results and SHA-256
digests. Files already present identically on main are marked explicitly.
The source copies were used locally for the audit; the immutable links
above and below identify the canonical files.

The newest PR53 delta must not be mistaken for a coupled Majorana
shooting theorem. Its [uniform bare shooting](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/october_ym_majorana_20261124/october/uniform_bare_shooting.md)
uses the original **pure Wilson** funded recursion, with
\[
t_i\le \frac{5v}{68}\widehat\beta_i^{-171/160},\qquad
\sum_{i\ge k}t_i\le\frac{5v}{68}
\left[
\widehat\beta_k^{-171/160}
+\frac{160}{11a}\widehat\beta_k^{-11/160}
\right].
\]
The [SU(2) derivative theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/october_ym_majorana_20261124/october/wilson_bare_shooting_derivative.md)
gives \(|F'(z)-1|<2^{-26}\) on its declared pure-gauge domain.
Its [independent review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/october_ym_majorana_20261124/october/actual_shooting_review.md) explicitly
leaves the supersymmetric critical-mass response open.

The accompanying [transfer result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/october_ym_majorana_20261124/october/wilson_majorana_transfer_compression.md)
has the exact compressions \(J^*T_mJ=T_g\) and a three-hole comparison.
Its full-trace lower bounds retain the original thermal partition function,
but these compressions are not identities of the complete source-dependent
renormalization map. They cannot replace any original source sector.

## 2. The strongest existing actual first-step bridge

The [one-step mass theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/october_ym_majorana_20261124/wilson/mass_root/one_step_mass.md) uses the actual
normalized 81-path block, all compact fine links, all retained and original
fermion generators, and \(|m|\le1/2592\). Its quadratic response estimate
specializes the first coarse connection to identity up to root gauge.
The averaging law includes every gauge-kernel denominator and the complete
positive lifted Pfaffian.

In its notation,
\[
G=(D_W(m)+Q^\dagger Q)^{-1},\qquad
K_m=3I-3Q\,\mathbb E_mG\,Q^\dagger,
\]
\[
\partial_mK_m
=3Q\,\mathbb E_mG^2\,Q^\dagger
+\operatorname{Cov}_m
\left(3I-3QGQ^\dagger,\frac12\operatorname{Tr}G\right).
\]
The trace is controlled as a connected insertion, without a volume factor.
Writing precisely its already defined constants,
\[
\|K_m-K_m^0\|\le C_1g^2,\qquad
\|\partial_mK_m-\partial_mK_m^0\|\le C_2g^2,
\]
\[
C_1=3(4M^2+64M^3)C_u,\quad M=2592,
\]
\[
C_2=3(8M^3+192M^4)C_u+
96C_{DG}S_\gamma^4.
\]
The factor \(96=4\cdot4\cdot12/2\) pays the two link orientations,
the complete trace, and its factor \(1/2\).

The same actual-law [replica theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md),
equation (13), gives the separated **pair** estimate
\[
|\operatorname{Cov}(f,h)|
\le
\frac{g^2\sqrt{32B}}
{2t\sqrt{1-\mathcal S_\kappa}}
\sum_{i,j}b_i(f)b_j(h)
e^{-\kappa\operatorname{dist}(i,j)/2}.
\]
The [actual-law construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md) supplies
\(\mathcal S_\kappa\le1/4\) on its explicit first-block coupling/curvature
rectangle. It retains the complete compact domain, hard factors, normalized
gauge kernels, and the lifted Pfaffian. It is not a theorem for an arbitrary
later interacting incoming density.

The [complete compact quartic theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/stage40_followup_20261124/quartic/complete_compact_quartic.md)
therefore proves
\[
\|\mathcal V_4\|_{\nu,\mathrm{root}}\le48C_0S_\gamma^5g^2
\]
for the full retained four-gluino coefficient, with all three pairings.
It also controls the complete original-source fourth degree, equation (15),
\[
\bigl\|[-\log\mathbb E e^{q_2}]_4\bigr\|_{
\nu,\mathrm{root};h,r_\eta}
\le
\frac{40}{3}
\frac{b_N^2e^{2\nu(R_N+2)}T_{\kappa-\nu}}{a-\nu}J_2^2.
\]
This latter bound is **not** asserted to carry \(g^2\).
Actual forest Haar endpoint rotations already produce local non-Gaussian
original-source coefficients at zero gauge fluctuation.
Any reference subtraction must retain those coefficients exactly.

## 3. Why this does not yet control one complete Ward mark at all degrees

Use the exact \(q_2\), \(F\), and \(\mu_{\rm av}\otimes dH(\Omega)\) of
the complete compact quartic theorem, equation (3):
\[
q_2=
-\frac12\chi^TC(3I-3QGQ^\dagger)\chi
+\sqrt3\,\eta^TFGQ^\dagger\chi
-\frac12\eta^TFGC^{-1}F^T\eta.
\]
Thus every original contact is already present. For canonical source rows
independent of \(m\),
\[
\partial_mq_2=
-\frac32\chi^TCQG^2Q^\dagger\chi
-\sqrt3\,\eta^TFG^2Q^\dagger\chi
+\frac12\eta^TFG^2C^{-1}F^T\eta.
\]
At each finite volume, exact differentiation gives
\[
\partial_m\log\mathbb E_m e^{q_2}
=
\frac{\mathbb E_m[(\partial_mq_2)e^{q_2}]}
     {\mathbb E_m e^{q_2}}
+
\frac{\mathbb E_m[(\operatorname{Tr}G/2)e^{q_2}]}
     {\mathbb E_m e^{q_2}}
-\mathbb E_m(\operatorname{Tr}G/2).
\]
The denominator has scalar coefficient one and is invertible in the full
finite exterior algebra. This does not assert a physical signed-Pfaffian
lower bound. The identity is a consequence of the existing complete kernel,
not new closure.

Already the mass derivative of its fourth degree requires
\[
\begin{aligned}
\partial_m\operatorname{Cov}_m(q_Y,q_Z)
={}&\operatorname{Cov}_m(\partial_mq_Y,q_Z)
+\operatorname{Cov}_m(q_Y,\partial_mq_Z)\\
&+\mathbb E_m\!\left[
(q_Y-\mathbb E_mq_Y)(q_Z-\mathbb E_mq_Z)
\left(\frac12\operatorname{Tr}G-
\mathbb E_m\frac12\operatorname{Tr}G\right)\right].
\end{aligned}
\]
The last term is the connected three-observable coefficient of the
logarithm of their joint generating function; it is not a product of two
covariances. The notation \(q_Y,q_Z\) is the existing complete atom
decomposition. At higher source degree, the full generating logarithm needs
the corresponding connected coefficients of every order. A full Ward
insertion adds its complete polynomial and source contacts as a marked
vertex in the same expansion.

Applying the pair theorem to an entire source exponential gives a finite
coefficient bound, but the direct bound
\(\|e^{q_2}\|\le e^{\|q_2\|}\) charges an extensive norm. It does not prove
the required volume-independent rooted connected sum. Applying it to
\(q_Yq_Z\) similarly need not pay a connector between \(Y\) and \(Z\).
The missing connected three-point payment appears before any difficulty
with infinitely many renormalization steps.

The existing [connected Majorana logarithm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/october_route_20261125/w5_soul_step/fermion/connected_majorana_log.md)
does prove all-degree fermionic convergence and marked bounds:
\[
q=\frac{4\varepsilon\|S\|_{1,\alpha}}{h(h-\Gamma)}<1,\qquad
\|\text{one complete interaction variation}\|_{\rm connected}
\le\frac{\|H\|_{h,\alpha;\mathrm{src}}}{(1-q)^2}.
\]
These are conditional on the complete input norm and covariance bounds.
Its equations (26)–(27) expressly hold \(M\) fixed. Derivatives of the
covariance, original source transport, and gauge normalization need
their own complete marks. Its bare supplier is useful; it does not
establish that the actual generated input obeys the same inequalities.

## 4. The precise joint supplier and the bounded next contribution

The [W5 full-source theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md), equation (17),
requires actual activities in its original labels and supports with
\[
\sup_x\sum_{i:x\in X_i}
b_i e^{(a+\delta)\operatorname{coverNumber}(B,X_i)}
\le\gamma,\qquad
\frac{4(2B+1)^4\gamma}{\delta}\le q<1.
\]
The ordered coarse scores, full Ward insertion, source transport,
normalization derivatives, all higher fermions, and coincident contacts must
be bounded in that same actual law and same support norm. Anchor and forced
restoration reserves cannot be spent a second time.

PR160's [one-Schur/one-score worksheet](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8adcec023a7c4c5fedcd2550908bc58148dd5afc/n1/research/cliff40_20261126/10/independent_w2_collar_review/hit_schur_score_worksheet.md)
identifies the first concrete unfilled supplier: actual \(11\) activity rows
for one complete Schur insertion and one coarse bond score, with direct
source contacts, original labels, and the complete body/denominator. The
[ordered mixed estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8adcec023a7c4c5fedcd2550908bc58148dd5afc/n1/research/cliff40_20261126/10/independent_w2_collar_review/bad_event_ordered_mixed.md) is an exact
normalized identity and finite bad-event envelope; it supplies no spatial
connected decay. The [crossing-weight bridge](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8adcec023a7c4c5fedcd2550908bc58148dd5afc/n1/research/cliff40_20261126/10/independent_w2_collar_review/c14_c15_crossing_weight_bridge.md)
requires the relevant physical Pfaffian weights in the same law; a raw
pure-gauge exceptional probability is insufficient.

This is also the Ward-restoration gap. PR53's
[full clover force theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd8b8f0bfa02826bef7d94f874f9f5609e1be24b/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_clover_ward_force.md) proves the
actual Haar equation-of-motion replacement of the normalized force by
\(g/4\) times the complete cubic insertion and bounds the clover Bianchi
defect. Its final paragraph leaves the Wilson-Laplacian insertion, weighted
second force differences, and the physical mass endpoint sign unresolved.
Those remaining insertions must be transported and controlled by the same
full-source renormalization map.

PR158's [coupled physical response](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md)
already has the exact fixed-output derivative
\[
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0}
=
\partial_m\mathfrak m
-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
 \partial_\beta\mathfrak m,
\]
including the explicit \(-\beta^{-2}\) cubic-defect contact.
Its relative bound (18), coordinate-matching bounds (22), and physical
normalization (24) remain hypotheses. The pure-Wilson derivative theorem
does not supply these joint hypotheses.

**Bounded contribution worth completing now:** establish and independently
review an explicit full-kernel holomorphic derivative bound, in the existing
complete contact-reference norm and at positive radii, for the actual
ratio-three Majorana integration. It must include the covariance, mean,
all original Gaussian contacts, and every fermion degree. This pays one
deterministic input to the marked \(11\) supplier. The accompanying marked
W5 tree calculation may then state the exact remaining same-law activity
price. Neither calculation alone is the missing physical gauge-cumulant
theorem, the next-input induction, or supersymmetry restoration.

No reduction of the source family, scalar mass contraction, selected
Fock sector, or new official score is proposed.

