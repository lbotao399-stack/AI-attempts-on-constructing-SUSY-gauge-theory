# Acceptance handoff for overlap 40.8 under the unchanged ledger

Issue #305; task `overlap-adjoint-20261205`; route `adjoint_overlap`.
Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro,
`/root/score_audit`, internal AI research and accounting handoff.
Date: 5 December 2026 (Asia/Shanghai).
Input main: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.

This map makes no assessment change. The authority is the existing
[ledger](../../milestones/ledger.json),
[acceptance catalog](../../milestones/catalog.md), and
[generated assessment](../../milestones/assessment.json) at that input.
It preserves all 75 milestones, 86 atomic gates, dependencies, weights,
and the separate regulator routes. The proof reviews below are distinct
internal AI reviews, not external human refereeing or formal verification.

## 1. Exact target arithmetic

The assessed route scores, including their explicitly admitted open-pull-request
evidence, are

\[
\frac{184}{5}=36.8\quad\text{(adjoint overlap)},\qquad
\frac{1012}{25}=40.48\quad\text{(Wilson--Majorana)}.
\]

Thus the requested lower bound is at least \(1012/25\), and the deficit is

\[
\frac{1012}{25}-\frac{184}{5}=\frac{92}{25}=3.68.
\]

All uncompleted overlap atomic leaves have integer weights except B08.5,
whose weight is \(1/5\). Every leaf within B08.1--B08.4 is already complete.
Consequently further scores have the form \(36.8+\text{integer}\) or
\(37.0+\text{integer}\). The least possible value above the required bound is

\[
\boxed{\frac{184}{5}+4=\frac{204}{5}=40.8},\qquad
\frac{204}{5}-\frac{1012}{25}=\frac8{25}=0.32.
\]

This is ledger arithmetic, not a claim that four new points are proved.
In particular, B02+B03+B07 give \(39.8\); adding B08.5 gives exactly
\(40.0<40.48\). Completing B08.5 together with four integer points gives
\(41.0\). Baseline credits, existing evidence, and the Wilson score cannot
be credited again to overlap.

## 2. A dependency-compatible four-point target

C08 and C10--C13 are already complete for overlap. The following two
unchanged gates therefore provide one exact four-point route; they are
not a replacement rubric or the only possible route.

| Gate | Credit | Full acceptance still required |
|---|---:|---|
| [C14](../../milestones/catalog.md#c14) | 2 | Prove the physical-resolution infrared/source integrability estimate required by the actual observables and blocking norm. Retain near-zero quartets, exact zero modes and topological saturation. A chiral-pair argument must control both its expectation ratio and separated profile factor, or supply another proved normalization mechanism. Dependencies: C08, C10. |
| [C15](../../milestones/catalog.md#c15) | 2 | Combine small-field integration, its complement, massless source control and operator extraction for the same regulator. Verify **every actual output parameter and interaction** against the stated next-step input hypotheses, with explicit constants, preserving physical source normalization, gauge covariance and the axial/breaking law. Dependencies: C11--C14. |

The positive first-block scalar body and the first-lift inverse bound do
not supply C14. Exact Schur composition does not supply C15. Actual
generated interactions, source weights and radii, locality/analytic
domains and normalization must satisfy the chosen next-input class;
an independently selected admissible input does not establish that fact.

Other current suppliers have their existing, separate endpoints:

- [B08.5](../../milestones/catalog.md#b085), \(1/5\): the actual critical
  trajectory must remain in the required locality and complete physical-source
  domain. The declared physical zero-soft-mass prescription must identify
  the coefficient of the complete renormalized local output, including every
  induced higher-fermion term, contact and conversion to physical units.
  Its dependencies are B08.1--B08.4. A complete C14 or C15 theorem is **not**
  added as a new prerequisite; the necessary source/domain estimates may
  be supplied directly on B08.5's actual domain.
- [C18](../../milestones/catalog.md#c18), 1: extract the extensive vacuum
  term within the same scale induction and bound all normalized retained
  source functionals after the gauge and fermion integrations, without an
  uncontrolled exponential volume loss. Its dependencies C14 and C17 remain.
  The first-block cancellation alone does not meet this induction criterion.
- [B02](../../milestones/catalog.md#b02), 1: the exact finite-regulator
  positivity alternative is contradicted on the stated algebra by the
  [thermal negative reflected form](reflected_null_direction.md) and its
  [review](reflected_null_direction_review.md). Its allowed asymptotic
  alternative remains a vanishing defect in the actual normalized,
  renormalized physical source functionals. B03 additionally requires the
  prelimit temporal test norm and shift bounds; B07 requires one common
  spatial subsequence with normalization, the full physical algebra and
  the controlled B02 defect. None follows from the suppliers below.

## 3. New bounded results and their review status

The author of each proof is identified in its header. Each accepted review
pins the exact proof/checker bytes. No row below completes a new gate.

| Proof and executable check | Proven contribution | Distinct review |
|---|---|---|
| [Complete first-block mass response](local_mass_full_output_identification.md); [check](check_local_mass_full_output.py). Author `/root/score_audit`. | Correct scalar factor \(3^{-6V_c}\); all mass derivatives with inverse bound \(156/(1+155m)\); every connected source degree including scalar-measure covariance; an actual thermal resonance obstructing pointwise replacement of the original vacuum by the coarse scalar body. | [Accepted bounded scope](mass_full_output_scope_review.md), `/root/closure_independent`. Equation (15) is explicitly **open**. |
| [Local mass spurion and complete contacts](local_mass_spurion_full_sources.md); [check](check_local_mass_spurion.py). Author `/root`. | Exact ordered kinetic matrix \(m+(1-m)^{1/2}D(1-m)^{1/2}\), original-source contact dictionary and axial spurion identity; local-mass radius \(1/1248\) and first-lift inverse bound 312. | [Accepted bounded scope](local_mass_spurion_scope_review.md), `/root/source_closure`. |
| [Sharp compensated-mass constants](compensated_mass_sharp_constants.md); [check](check_compensated_mass_sharp.py). Author `/root/closure_independent`. | Exact \(c_3=3/8\), complete-field source domination, and a full-coordinate algebraic countermodel to moving compensation outside the gauge integral. | [Accepted bounded scope](compensated_mass_sharp_scope_review.md), `/root/score_audit`. |
| [Free thermal compensation order](free_thermal_compensation_order.md); [same check](check_compensated_mass_sharp.py). Author `/root/closure_independent`. | At identity links, \(\left|\log(G_2/p_0)-(6/\pi^2)\log N\right|\le6000000\), and \(0\le\log(G_3/p_0)\le221184\), for even \(N\ge32\); order three is least within the stated binomial family. | [Accepted bounded scope](compensated_mass_sharp_scope_review.md), `/root/score_audit`. No interacting gauge-integral conclusion. |
| [Original source-column conditional box](source_columns_conditional_box.md); [check](check_source_columns_box.py). Author `/root/source_closure`. | Conditional full-source/vacuum comparison using only the original source and marked columns; an actual local-energy probability bound. | [Accepted bounded scope](source_columns_scope_review.md), `/root`. The probability of the full qualifying exterior class remains open. |
| [First-block compensated vacuum](first_block_compensated_vacuum.md); [check](check_first_block_compensation.py). Author `/root`. | Exact complete-field factorization and a uniform first-block logarithmic error at most \(583717365024768/N^2\) for \(N\ge468\). | [Accepted bounded scope](first_block_compensated_scope_review.md), `/root/closure_independent`. The retained-field integral in its equation (14) remains open. |

## 4. The original gauge integral still to bound

Use exactly \(p_m,G_3,Z_0,r\) and the physical terminal rows defined in
[the sharp-constant note](compensated_mass_sharp_constants.md). There are
\(12N^4\) fine Grassmann coordinates and \(r=12\cdot32^4\) terminal
coordinates on \(N=32\cdot3^j\), \(j\ge1\). For every ordered terminal
coordinate word, its comparison is

\[
|I_J(U)|\le
\left(1+64\sqrt{\frac83}\right)^{r/2}G_3(U).
\]

Arbitrary prescribed source rows retain the exact Hermitian Gram factor
and all original physical row normalizations from that proof.

The remaining sufficient fixed-resolution supplier is the actual
**same-field** bound, uniform on the original running coupling domain:

\[
\boxed{
\sup_{\substack{N=32\cdot3^j,\ j\ge1\\
                 \beta\text{ in the stated running domain}}}
\frac1{Z_0}
\int\prod_e dU_e\,\prod_p W_\beta(U_p)\,
\frac{p_{1/N}(U)^3p_{\sqrt3/N}(U)}{p_{\sqrt2/N}(U)^3}
<\infty,
\qquad
Z_0=\int\prod_e dU_e\,\prod_pW_\beta(U_p)\,p_0(U).
}
\]

The gauge weight, Haar integrations, complete Pfaffians and denominator
are those of the original overlap model. All factors inside the numerator
are evaluated on the same gauge field. This sufficient comparison must
also be matched to every source/composite and physical norm needed by
the intended application of C14; the ledger permits another valid
normalization proof.

The first-block theorem reduces this expression to the exact retained
Pfaffian integral in its equation (14), with multiplicative errors
\(\exp(\pm583717365024768/N^2)\). It never divides by the massless
retained Pfaffian, which can vanish. The free thermal estimate concerns
one field. Neither it nor bounds on separately integrated massive
partition functions prove the boxed estimate.

For the conditional-box alternative, a cutoff-independent positive
probability of the **entire** qualifying exterior class under the original
complete terminal law would supply the unrestricted fixed-resolution
comparison. The proved local-energy probability controls only one part
of that event. The original source-column bounds, marked-column bounds,
and availability of a supported invertible reference on the same exterior
must still be established with the required probability.

## 5. Complete-output and physical-mass handoff

The full mass-response formula is equation (14) of
[the mass-output note](local_mass_full_output_identification.md).
At every even source degree it contains both the derivative of the Schur
kernel and the connected response of the scalar fine Pfaffian measure.
Its open quadratic-degree estimate (15), and the corresponding complete
higher-degree connected spatial sums, must be controlled in the prescribed
physical row and locality norms. The conditional supremum written there
is sufficient; the weaker bound after the original coarse-gauge integration
is allowed when it meets the actual construction's hypotheses.

At fixed physical output coupling, the original derivative remains

\[
\partial_m-
\frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta,
\qquad
\text{physical Ward conversion }\frac{a}{\partial_m\mathfrak m|_{\beta_0}}.
\]

The same connected expressions must include the original gauge-action
insertion, all source/current derivatives and coincident contacts.
Conditioning of these displayed denominators, the actual critical-domain
inclusion and the physical conversion remain to be proved at their
required uniformities. A positive scalar body, bounded unaveraged kernels
or a bare axial selection rule alone do not establish those conclusions.

After any proposed gate closure, the next contribution must provide its
complete proof, exact input/evidence pins and a separately attributed
acceptance review. Only then may a separate scoring contribution update
the justified overlap leaves and regenerate the assessment through the
[existing workflow](../../milestones/workflow.md). This handoff changes
neither the shared ledger nor any score.

Signed: ChatGPT GPT-6 Astra Pro, `/root/score_audit`.
