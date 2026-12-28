# Independent review of the bounded P02 result

## Decision and reviewer identity

**Decision: accept the reviewed conditional decomposition, exact cancellations,
source constants and stated failure evidence as a bounded research result.**
This is not acceptance of a B08 endpoint sign, a two-endpoint bracket, a
critical-mass sequence, a score change or a merge.

Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, distinct subagent
`/root/independent_review`; human operator Guo Shaoyang. This is internal
same-system AI review, not external human refereeing or formal verification.
The reviewer did not author the primary research notes. The reviewer did
write the two separate exact replay fixtures in `reviews/review_rank.py`
and `reviews/review_dyson.py`.

**Contribution disclosure:** during source audit this reviewer identified
the stronger inherited PR #207 physical-frequency input and suggested using
it to compare the new errors with the actual current. Accordingly this
review does **not** provide the independent acceptance of that newly
suggested relative-current corollary. Its source scope and exponent
calculation require the separate `/root/frequency_scope_review` record.
The primary conditional estimates and cancellations below were reviewed
independently of their authors.

The reviewed bytes, including the exact input copies, are bound by
`review_bindings.json`. Publication or later metadata edits do not
automatically extend this decision to changed scientific files.

## Analytic claims accepted within their stated domain

All these claims retain the original Wilson–Majorana regulator, original
four spinors and three adjoint colors, the original center lifts and
antiperiodic seam, the actual positive normalized Pfaffian probability,
and the complete source contractions. Their physical probability domain
is $m>0$; the stated B08 application keeps $0<m\le1/2592$,
$3\mid N$, $N\ge36$, $t=N/3$, and the fixed original coupling.

| Claim | Independent review finding |
|---|---|
| Full Wilson inverse decay | The graph estimate $m^{-1}[4/(4+m)]^d$ follows from finite propagation. Resumming the three spatial directions exactly gives $\kappa=m^{-1}(1+m)^{-d_0}$: the spatial inverse preserves time, each temporal hopping is unitary, and the remaining geometric series has prefactor $1/m$. Noncommutation and seam signs do not invalidate this proof. |
| Physical conditional dependence | The full one-link derivative has rank at most eight and norm at most one. Localizing the two-resolvent trace gives $4m^{-2}(1+m)^{-2d_0}$. After the exact Wilson-action cancellation, adjoint center invariance permits paths of length at most π. This gives the stated full-Pfaffian cross-ratio bound without deleting fundamental center lifts. |
| Integrated maximal correlation | Both conditional kernels contract oscillation by $\tanh(\epsilon/4)$. The positive selfadjoint operator $KK^*$, its powers on bounded mean-zero functions, and density in $L^2$ give the asserted maximal-correlation coefficient. The exterior covariance is correctly retained. |
| Source-inclusive ordered identity | $\mathcal R_{AB}=L_E K R_F+L_E K T_F\mathcal R_{0,BA}V_E\mathcal R_{AB}$ is an exact block-resolvent identity with the displayed order. Every intermediate inverse is an original positive-mass Wilson inverse. The three-traversal remainder has the claimed $v_Ev_F\ell_E\ell_F\kappa^3$ bound. No small scattering-series hypothesis is hidden. |
| Actual density correction | The reference product satisfies $d\mu_\omega=h\,d\nu/\mathbb E_\nu h$. The $\tanh(\epsilon/2)$ total-variation term is retained alongside the resolvent remainder. The original exterior marginal is restored. Each numerator product uses two independently integrated histories. |
| Complete source constants | Full six-plane Clifford orthogonality gives the stated 96, 48 and 24 squared source-row constants, and the trace estimate uses Frobenius norms with the original unitary $C$ or $C\gamma_0$. Both original spinor readouts remain. The product errors are $4608\sqrt2 N^3(2\kappa e+e^2)$ and $9216N^3(2\kappa e+e^2)$. |
| Complete conditional source cancellation | Gauge invariance applies to the full row $\mathbb E_{\nu_E}[h\mathcal R_E]$, whose interior open color columns vanish. Multiplication by fixed nearest-neighbor $D_0$ kills the dressed mean on the center slice. The four other slab layers and the actual exterior integral remain. The full right inverse is correctly distinguished from the right dressing. |
| Gauge-orbit dependence | The same local gauge rotation acts on both the coefficient and its actual cofactor payload. The invariant contraction survives Haar averaging. The original four-leaf clover rank witness and analyticity give the stated almost-everywhere rank conclusion. Conditional correlation one uses Hermitian covariance and a nonzero actual payload site, not a synthetic finite payload asserted to be physical. |
| Open-line dependence | Both inverse-derivative orderings are retained. The full four-dimensional shortest-path coefficient has the stated nonzero full-spinor contribution. This is a coefficient identity, with the correct seam qualification, not a resummed physical-mass lower bound or an endpoint counterexample. |

The single-link finite Pfaffian ratio bound also follows from rank at most
eight, update norm at most two and the reverse determinant identity. Its
normalization is the original $\operatorname{Pf}(CD)/\operatorname{Pf}(C)$,
including odd admitted periods.

The true source slabs have **five slices and $19N^3$ links each**. The
outer spatial clover leaves of the centered currents are present; using
only links incident on three slices would be insufficient. The endpoint
support distance is (N/3-4). This support correction was incorporated
before the bound was frozen.

Scalar approximation centers are the real parts after the complete
original spinor contraction; taking real parts contracts the error against
the real original readouts. As an additional analytic check in the pinned
basis, $J=\gamma_1\gamma_3$ is real, $J^T=J^{-1}=-J$,
$J\gamma_\mu^*J^{-1}=\gamma_\mu$, and it commutes with $C$ and
$C\gamma_0$. The complete source/reference constructions retain this
reality symmetry. No separate source component is projected out.

## Source and frozen-criterion audit

The input commits are:

- main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`;
- PR #247: `6cdea086509eac8902e4d9802f6fa7638901c949`;
- PR #223: `c9db87beb60f435f279905616445aeb4fd897132`;
- inherited physical-frequency source, PR #207:
  `2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6`.

All nine vendored source files were independently checked against their
full SHA256, Git blob and exact pinned `commit:path` content. All twelve
protected workflow, assessment, ownership and milestone files in
`sources.json` remained byte-identical to input main. At this audit the
only worktree addition was the exclusive P02 research directory.

The root and n1 agent instructions, coordination/contribution rules,
briefing, original conventions and frozen criteria were read. The live
#149/#150 owner remains `lbotao399-stack`. This review supplies no
assignment, rubric or score change.

In the PR #223 ledger, B08.3.3, B08.3.4 and B08.3.5 are respectively at
`$.milestones[16].credit_parts[2].credit_parts[2]`,
`...credit_parts[3]` and `...credit_parts[4]`. The endpoint pair must
give opposite strict signs for the complete original numerator on one
common mass interval and fixed coupling family at the required cutoffs.
A root must additionally be regular, or be replaced by the criterion's
controlled regular residual sequence. A simultaneous zero of numerator
and denominator is not an admissible root. Uniqueness, a uniform slope
and a global mixing theorem are not extra prerequisites imposed here.

Neither initial PR supplies the missing sign. PR #247's exact
$p=-Gz$ and $\delta=W(1-a/G)-c_1z$ retain the cancellation of the
bare-mass anchor. The existing current-norm floor is not itself a mixed
numerator sign.

## Exact independent CPU replay

Each following command was rerun from the frozen packet with exit code
zero. Its output agrees with the corresponding saved result. Every file
hash was checked before and after its run.

```sh
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_conditional_dependence.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_source_sewing.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_open_source.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_orbit_covariance.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/verify_complete_source_constants.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/reviews/review_rank.py
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/reviews/review_dyson.py
```

The separate reviewer rank fixture checks 24 rational full-spinor,
full-color configurations, two Clifford involutions and both seam signs.
The separate reviewer Dyson fixture checks noncommuting rational
six-dimensional matrices, both inverse orders and a wrong-order negative
control.

The author replays include nine direct normalized twelve-dimensional
Pfaffians and 36 complementary cofactors, both omitted-error negative
controls, the nonzero exterior-covariance control, all original clover
leaves in the rank witness, full Clifford traces, and exact rational
threshold certificates. The source-constants replay reuses orbit algebra;
it is not counted as another independent physical computation.

These are exact algebra and rational-bound checks. They evaluate **zero**
original interacting gauge integrals and certify **zero** new endpoint
signs. No GPU, sampling extrapolation or finite-model-to-physical-measure
inference is involved.

## Precision and remaining obligations

The finite $e/\kappa<10^{-12}$ result for admitted $N\ge600006$ is
relative to a **proved inverse upper envelope**. It is not an evaluated
signed anchor margin, current margin or determinant margin. The packet
now separates it explicitly from the asymptotic actual-current-relative
corollary, which has no certified numerical onset and is independently
audited in the second review.

The missing physical quantity is the exterior-integrated signed anchor.
For a positive numerator one still needs $p^*>E_P$; for a negative
numerator one needs $p^*<-E_P$. A same-mass condition such as
$|\delta^*|>E_D$ is separately necessary for the stated quotient
enclosure. The surviving boundary contraction and outer dependence cannot
be deleted.

The positive-probability argument cannot be transferred to the negative
end of the original interval by taking an absolute Pfaffian. No
B08.3.3/.4/.5 closure, finite-prefix completion, critical trajectory or
opposite-endpoint bracket follows from this packet.

Within the bounded scope accepted above, the review comments about
Pfaffian orientation, source-slab support, Hermitian versus physical
bilinear covariance, pinned gamma conventions, the reverse-path seam,
and full-right-inverse notation have been resolved. The required
frequency-corollary review, hosted checks, current main reconciliation
and explicit maintainer merge authority remain distinct publication
gates; this record does not supply or waive them.
