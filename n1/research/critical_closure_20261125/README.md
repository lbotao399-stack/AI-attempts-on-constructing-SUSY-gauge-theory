# Critical Wilson blocking: stronger reference gaps and exact mass precision

25 November 2026. Human operator: Li Botao. Research and separately
attributed AI reviews: ChatGPT, GPT-6 Astra Pro. [Task #69](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/69).
Input: `a573a6a4aab8412655530317e6e4fae2dac7e617`.

The canonical Wilson score at this input is **40/100**, not the historical
36. This packet strengthens the actual auxiliary reference used by the
construction and determines exact mass/source conditions that a complete
physical iteration must meet. It does **not** complete C14 or C15 and
requests **zero additional points**.

## 1. A genuine all-depth reference improvement

The actual increasing-coordinate cell tree gives, on every original
compact gauge field,

\[
 \operatorname{Re}(D_W(m)+Q^\dagger Q)\ge(m+1/108)1.
\]

For the actual repeated massless free family,

\[
 \|(D_b+Q_3^\dagger Q_3)^{-1}\|\le\frac{27\pi^2}{4},
 \qquad \frac{4374\pi^2}{27\pi^2/4}=648.
\]

Keeping the **same** compact curvature stabilization, all of its
opposite interaction, every winding term, and the old complex-link
radius, this yields

\[
 \operatorname{Re}(D_j^++Q_3^\dagger Q_3)\ge1/108,
 \qquad |m|\le1/216,
\]
\[
 \|(D_j^++m+Q_3^\dagger Q_3)^{-1}\|
 \le216\quad\text{on real compact links},
 \qquad \le432\quad\text{on the original complex polydisc}.
\]

Here `m` at later depths is the **current auxiliary reference mass**.
It is not identified with the microscopic interacting critical mass.
These are lifted fluctuation bounds, not a physical mass-gap result.
The older complete C12 component has additional interaction/source
constants and its own narrower stated mass restriction. Those must be
rechecked before extending that component's full input domain.

On the first block a stronger local curvature statement is available:

\[
 \operatorname{Re}(D_W(m)+Q^\dagger Q)
 \ge(m+1/2-10\delta)1+\tfrac12 Q^\dagger Q.
\]

For `|m|+10 delta<=1/4`, its complete inverse is bounded by four.
At component link radius `1/2048` it obeys the explicit bound
`8 exp[-d(x,y)/256]`. The full mean, conditional Pfaffian coefficients,
and original source contacts are retained.

## 2. Exact mass transport and a harmless reference pole

On an allowed thermal flat reducing channel, with the original
physical dilation `b=3^j`,

\[
 D_b(0;m)=\frac{2bm}{2+(b-1)m},\qquad
 D_b(0;m)^{-1}-\frac{1-b^{-1}}2=\frac1{bm}.
\]

At `m=-2/(b-1)` the Gaussian body's zero produces a pole in the first
formula. The complete original/retained-source polynomial is nevertheless
finite, including saturation, and integrates to the original nonzero
fixed-field functional. At `b=6561`, the exact resonance `m=-1/3280`
already lies in the old signed interval. The pointwise example does not
assert that its body zero survives full gauge-history integration.

The original terminal reference tolerance `|D_b(0;m)|<=1/2592` is
equivalent to the exact interval

\[
 -\frac2{5185b-1}\le m\le\frac2{5183b+1}.
\]

Vanishing terminal mass is equivalent to `bm` tending to zero.
A fixed-order bound `|m|<=C(K/log N)^p` alone does not imply this
when `b=RN/ell` at fixed physical resolution. Applying the same
mass-coordinate test to an interacting remainder requires the actual
matching theorem; it is not proved by the free calculation.

Exact recentering is allowed, with the opposite mass bilinear retained.
For all twelve original site Majorana components its exponential has
the exact coefficient norm `(1+|m|h_fine^2)^6`. This is an explicit
price in the existing source norm, not a free deletion of the relevant
interaction.

More specifically, the singleton mass compensator itself has the exact
GOOD and global input norm `6 |m| h_fine^2 exp(1024a)`. The existing
input budget admits it whenever
`|m|<=epsilon_P/[162 h_fine^2 exp(1024a)]`. This is a verified input
statement for that compensator alone; the rest of the physical
interaction still has to fit the remaining budget.

## 3. The signed normalization cannot be avoided by smoothness alone

For the existing full gauge spectator class at every fixed cutoff,

\[
 \sup_{\substack{O\text{ smooth, real and gauge invariant}\\
                     \|O\|_\infty\le1}}
       |\langle O\rangle_m|=\frac{Z_{\rm abs}(m)}{Z_m}.
\]

The tests `w_m/sqrt(w_m^2+epsilon^2)` prove equality with a sharp
explicit error. The ratio is **not** proved to diverge. A fixed local
or uniformly derivative-bounded algebra is a different controlled
space and needs its own comparison with the complete construction.

## Proofs and separately attributed reviews

| Result | Proof and exact check | Separate AI review |
|---|---|---|
| Unrestricted compact first-block gap and locality | [Tree proof](gap/all_compact_cell_gap.md), [verifier](gap/verify_all_compact_gap.py), [certificate](gap/all_compact_gap_certificate.json) | [Tree review](closure/all_compact_gap_review.md) |
| Intrinsic curved first block and complete source shift | [Cell proof](closure/wilson_cell_gap.md), [verifier](closure/verify_wilson_cell_gap.py), [certificate](closure/wilson_cell_gap_certificate.json) | [First-block review](sources/first_block_independent_review.md), [complex-locality review](review/source_and_locality_review.md) |
| Unchanged all-depth compact reference | [All-depth proof](closure/all_depth_reference_gap.md) | [All-depth review](mass/reference_gap_independent_review.md) |
| Exact mass flow, full-source pole and compensation | [Mass proof](mass/critical_mass_precision.md), [verifier](mass/verify_mass_precision.py), [finite output](mass/verification_result.json) | [Mass review](sources/mass_independent_review.md) |
| Smooth-spectator normalization obstruction | [Source proof](sources/smooth_spectator_normalization.md), [verifier](sources/verify_smooth_spectator.py) | [Source review](review/source_and_locality_review.md) |

The [verification manifest](verification_manifest.json) records executed
commands, runtime versions, outputs, and source hashes. The exact finite
programs check the matrices, word identities, and full Grassmann
polynomials they execute; the all-field/depth/volume conclusions use
the written proofs. These are internal AI reviews, not external human
refereeing or formal proof-assistant certification.

## The remaining physical closure

The unresolved C15 estimate is still the complete **physical** output
in its next input norm: actual running coefficients, the compensated
scalar and higher-fermion remainder, the required fine source radius,
and normalized sources on the interacting critical mass trajectory.

The new gap bounds close a reference-constant subproblem. The exact
mass polynomial shows how to change reference without losing the
theory, and states the terminal precision the mass-coordinate argument
would need. Neither supplies critical signed source normalization or
nonlinear irrelevant contraction. Those are the next genuine tasks.
See the [work packet](work_packet.md) for the exact scope and handoff.
