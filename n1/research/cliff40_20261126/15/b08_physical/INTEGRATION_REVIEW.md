# Integration review: actual saturation, conditional physical sources and the reference determinant

26 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_fixed_rate` research agent.
The reviewer is distinct from the authors of the saturation and physical-source
components. The reviewer authored the determinant component; its independent
mathematical review is the coordinating agent's
[separate review](determinant/review/INDEPENDENT_REVIEW.md). This document
reviews the assembly and its scope. It does not claim an independent review
of the reviewer's own determinant proof, external human refereeing, or formal
proof-assistant certification.

**Verdict: accepted for the stated bounded continuation. B08 remains open and
accepted Wilson score40 is unchanged.**

The versioned files and exact replay results are recorded in
`integration_review_receipt.json`. I read the root README, the three complete
proofs, the pinned original Ward condition and coupled physical response,
the actual-law moment input, and the one-copy/common-domain inputs used in
the assembly. I independently executed both other authors' verifiers.

## 1. The three domains have not been identified with one another

| Statement | Domain actually proved | Inference not made |
|---|---|---|
| Complete retained saturation and the full matrix contraction | Every real compact fine field, the original forest coisometry, and the entire signed interval `|m|<=1/2592` | An inverse of the physical Wilson operator, a signed determinant lower bound, or an interacting root |
| Curvature powers and complete physical current Ward marks | The actual normalized first forest/81-path law at identity coarse center, with its complete fine-field complement and lifted Pfaffian | A fixed compact supremum bound, integration of every coarse field, a connected marked norm uniform in volume, or later-scale membership |
| Positive reference determinant and nonnegative-mass reference sign | The exact compact-reference amplitudes obtained by the pinned fixed-period weak-coupling limit, for every `3|N`, `N>=9` | A period-uniform rate for that limit, an interacting determinant margin, a physical endpoint, or the required fixed-output-coupling slope |

The physical-source theorem and saturation theorem can be composed because
the latter is pointwise for the same original compact variables and signed
mass interval. The source theorem then integrates that inequality against
the exact positive lifted law whose curvature moments it cites. The pure
curvature powers of `g` use identity coarse center. At a nonflat stationary
center the deterministic curvature remains, as the source note explicitly
states. The complete fine compact complement is present; the coarse
complement has not thereby been estimated.

The joint mass/coarse/source extension uses the same PR173 science pin
`94e92ae5657274ee132779de563dae700ac32a1a`, with the full scalar response.
Its displayed global exponential and mass-polynomial volume factors remain.
The first canonical law is not identified with the tagged October law,
and no growing history follows from the first-step result.

## 2. Exact scalar bookkeeping and the README constants

The retained change of integration variables supplies the exact factor
`3^(6 V_c)` that cancels the original `3^(-6 V_c)`. Thus the coefficient
estimate is relative to the lifted scalar. The unsaturated body remains

\[
 H_{\rm body}=3^{-6V_c}H_{\rm lift}.
\]

It is not the physical partition function. Conditional saturated scalars
are not asserted positive. Positivity of the full thermal physical
partition is used only after the entire coarse-gauge integration; the
strict upper bound retains its volume dependence.

The constants in the root README are exactly

\[
 23329^2=544242241,\qquad
 544242241-2592=544239649,
\]

\[
 4\cdot24\cdot24\cdot2592
 =2304\cdot2592=5971968,
\]

\[
 4\cdot12\cdot24\cdot2592
 =1152\cdot2592=2985984.
\]

Here the factor four is the original complete spinor trace; the row
weights 24 and 12 are those proved from the complete six-plane and
electric clovers. The centered time difference has two coefficients
of absolute value one half, so it adds no factor two. The timeslice
weight `V_s`, the actual-law `log(B)/t_0`, and the strict factor with
exponent `6V_c-1` all remain. The README does not reinterpret these
conditional lifted-scale upper bounds as fully physical amplitudes.

The original current determinant ratio has degree two in each of its
numerator and denominator. A common scalar multiplying all six raw
amplitudes therefore cancels exactly. Its derivative cancels as well
in the corresponding degree-four derivative Wronskian. This includes
the physical partition function and a common `H_lift` scaling.
Consequently a separate quantitative lower bound on the common physical
partition function is not a prerequisite for this direct Ward comparison.
The missing nonzero denominator is the raw current determinant itself.
The source note was clarified during this review to state this distinction
explicitly. No scientific inequality was changed by that clarification.

The strict fixed-degree upper estimate also shows why an absolute error
at the lifted scale need not be a small relative error at the scale of
the raw current determinant. The README retains this obstruction.

## 3. Original fields, sources and Ward terms remain complete

The exact forest cancellation applies to gauge-invariant color
contractions, including both differentiated frame terms. It does not
remove arbitrary colored sources: their full Haar polynomial and all
mixed coefficients remain. The complete source-source Gaussian contact
is present before and after retained saturation. The bounds remain
polynomial through physical Wilson zeros.

The odd current variation retains both its two-spinor term and its full
bosonic curvature-square term, including the `gamma_5` contribution.
The other action and kernel Ward terms are explicitly outside this
source-variation calculation and have not been declared zero. Every
source degree, original mass pair, spinor position, clover leaf and
temporal sign remains. The complete coefficient sums are upper bounded
by exponentials; their exact terminating polynomials are not replaced
by source truncations.

The rank and matrix-norm comparisons in the saturation proof are
inequalities on the full retained/source matrix. They do not change
the field content or the physical source functional.

## 4. Reference margin and the precise physical gap

The determinant proof's complete harmonic contribution, all momentum
terms and both thermal images remain. The positive axis contribution
is a lower bound extracted from a nonnegative complete double sum;
the complete sum is still the reference determinant. The original
`N=6` contact is not discarded to extend the theorem.

The exact conclusions used in the README are

\[
 \delta_{N,0}(m)>0
 \quad(3\mid N,\ N\ge9,\ |m|\le1/2592),
\]

\[
 \mathfrak m_{N,0}(m)>0
 \quad(3\mid N,\ N\ge9,\ 0\le m\le1/2592).
\]

The latter is a sign statement for the reference at nonnegative mass,
including `m=0`. It is not an endpoint theorem for the original negative
interacting interval. The period-independent scaled determinant bound
is only on the displayed bounded scaled-mass window. A negative mass
sequence bounded above by `-c/log N`, with fixed `c>0`, eventually lies
outside every fixed `|m|<=M/N` window. No renormalized-mass comparison is
substituted for this missing physical relation.

The active fixed-output-coupling route requires the exact tangent

\[
 \partial_m-
 \frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta.
\]

The original PR75 fixed-bare condition and its fixed-terminal-coupling
variant are not equivalent prescriptions. The packet preserves that
distinction and supplies neither the graph nor nonvanishing of its
coupling derivative. It does not infer the opposite mass endpoint,
both coupling faces, source independence, or a nontrivial interacting
odd sector from the reference theorem.

## 5. Verification and publication boundary

I independently executed

```sh
python3 -I -B verify_complete_physical_saturation.py --check
python3 -I -B verify_physical_ward_sources.py --check
```

in their respective component directories. Both passed. The first
checked 440 exact finite algebra statements and 12 immutable source
blobs. The second checked the complete clover/path, directional
derivative, moving-frame, Clifford, source-sum and mass-pair algebra,
including 1008 original and 1008 transformed directional derivatives.
These finite programs do not certify a probability estimate by sampling
or infer an all-period theorem from finite fixtures.

The determinant component has its separate author replay and coordinating
agent's independently authored rational-arithmetic review. This integration
review accepts its assembly only at the reference scope recorded above.

The intended publication is restricted to
`n1/research/cliff40_20261126/15/b08_physical/` and a substantive append to
`AGENT-DISCUSSION.md`. Earlier packets, ownership records, frozen criteria,
route records, score files and issue status remain unchanged. This is a
review of that preservation intent and the assembled files, not an assertion
that a remote diff has already been checked. The parent must verify the
actual outgoing diff separately.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/b08_fixed_rate` research agent.
