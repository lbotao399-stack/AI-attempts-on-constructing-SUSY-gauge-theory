# A complete interaction after one physical block

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C15 at C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Output [adjoint overlap](./). Input main **0f9834ae9be77de7cd29a3cc454da17e435f664d**,
tree **149994bb99fd1f0f99790bec7f91be2bfdb7a732**. Use this
revision for the pre-existing local sources throughout this packet.
Map 1.11.0 [ledger](../../milestones/ledger.json)
**07af087eb41a8178346ff6de3d4ce44caab6a7a1**,
[assessment](../../milestones/assessment.json)
**834493ba045fb3cce9bbf225aa5f0ca0dd3bdc36**.

## 1. Test

[Response (3)](overlap_neutral_decay_response_dec24.md),
blob **87e5d54eea221bbf9b25124389e0875a003f4e94**,
sums free centers through degree $\beta^{1/1000}$.
[Action (5)](overlap_neutral_decay_action_dec24.md),
blob **c561d00a3e68b022dfe66a07116abce2ffcad545**,
allows all degrees with a small **sum** of slot radii.
[Real compact stability (2)](continuation40/uv/real_compact_input_stability.md),
blob **4f776fdb0ac84fb26cc9fa1ad52fb621f1919874**,
needs reentry even at small curvature and does not admit an arbitrary
rough coarse array in its logarithm.

Test a positive radius **per slot** at every site, with all
degrees and connected supports $X$ summed at every root with
weight $\exp(s|X|)$ for fixed $s>0$. Use a density on the whole
compact gauge image. Require a second integration theorem on a
class specified directly by the resulting coefficients.
Track the physical massless source, gauge and fermion parameters,
real derivatives, full ordered contacts and the axial identity.
Compare separately with the required normalized tests in
[C14.2](../../milestones/spectral_sources_1_11.md) and the
three [C15 clauses](../../milestones/catalog.md#c15).
Seek distinct technical and scope review.

Use the [obstructions](../../milestones/obstructions.md)
G01–G05, G19, G21, G28–G31 and G33–G35. A positive-chart
bound allows a change of law entirely outside the chart.
A theory of the conditional logarithm alone also risks
dividing a saturated coefficient by zero. Instead keep the
unintegrated weights of the large coarse faces and allow a
bounded collection of *positive* quadratic terms to be omitted
from the reference on their supports. Their full integrands
must be priced together with the omissions. Test the massless
case without dividing by the physical Pfaffian.

## 2. Regulator

Use [the original product](gauge_weight.md), the
[orientation](measure_and_chiral.md) and the
[ternary kernel §§1–3](uv20_exact_blocking.md),
blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
Take the thermal sequence in
[target §2](overlap_neutral_decay_target_dec24.md),
blob **cc009c22603d4cd79ea6dfdbfff7ee68d5db9a53**.
Thus $a=(32\cdot3^j)^{-1}$, $N=32\cdot3^i$, $i\ge j\ge2$,
$\beta=4/g^2=3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8}$
with the same allowed $\xi$. All fields are periodic in space,
links periodic in time and the spin boundary antiperiodic in time.
Use every spin and adjoint color and $0\le m\le1$ including zero.
With $\Gamma$ the chirality and $H$ the Hermitian Wilson kernel, the
[November gap, lines 37–215](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L215),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**,
and [half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**,
give on the original support
$$
 H^2\ge(1-30/60)1,\qquad
 D=(1+\Gamma\operatorname{sign} H)/2,\qquad
 D_m=m+(1-m)D .
$$
Indeed the adjoint shift commutator norm is at most twice
the fundamental chord $1/120$ and the spin seam is central.
No new overlap is evaluated on the coarse image.

Write $C,C'$ for the spin charges at two consecutive levels,
$\lambda$ for the incoming field, $\chi$ for the outgoing field,
and $Q$ for the actual transport to each root with coefficients
$1/9$ on its $81$ sites. Start with
$\lambda=a^{3/2}\lambda_{\rm physical}$. The physical step has
$$
 \begin{aligned}
 &\exp(\lambda^T C D_m\lambda/2+\eta^T\lambda),\\
 &K=3^{-6V_3}\exp\!\left[
     \tfrac32(\chi-Q\lambda/\sqrt3)^TC'
                        (\chi-Q\lambda/\sqrt3)\right] .
 \end{aligned}                                                       \tag{1}
$$
Here $\eta$ is the full list of independent left tags and
$V_3$ counts outgoing sites at this step. Insert the kernel in
the original gauge product with **probability** Haar measures.
Keep the scalar constant of the Wilson exponential and the
unscaled smooth factor $w$. Take straight products, solve the
last link and integrate all unsolved links. At the next step
$\lambda$ denotes the entire preceding retained field at its
own spacing. Test $1\to3\to9$ in fine lattice units before
asking for any estimate independent of the number of steps.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
