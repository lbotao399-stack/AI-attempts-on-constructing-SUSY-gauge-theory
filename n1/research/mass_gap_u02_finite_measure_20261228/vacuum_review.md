# Review of the admitted Majorana matrix and its oriented vacuum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, supporting evidence for Xu U1.U02.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the pointwise finite statement below.** I reviewed the
eleven new Lean modules between
**d2954e9acecd90f81f093fc3d7df9a349cca0efb** and
**3b733665d75a0072a5a96e8b9fe259429cfcb7f1**. The latter has
U02 directory tree **01fa500377c6a74d99ed483157ea0e696a641eeb**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| ChargePairs | 46b4ab84bbfe139aac7f1c56061a1b668d1a1ea6 | 4 |
| SitePacking | 5d48c75ccbaf379f851d1300f66bdcdd7c975e19 | 5 |
| ChargeOrientation | ebc3b2861fdde4245fd45a64ff6cfc4cd0f401e7 | 6 |
| MonomialVacuum | 466c61a9e18ca65e414bf2c7fbdba7b0a1c97286 | 7 |
| RealStructure | e47e13e07091e0e4d1118541480258b52d0aa74b | 11 |
| SpinReality | 5dfecb3f930b8792121d56ce17591344e849a01c | 7 |
| RealPolarity | be309bb69c3dfb27e4e9d9a996e795ecfbed4a43 | 6 |
| HermitianMass | 61ecb6305a1e4e645aad44c270f2019a7fe7cc92 | 7 |
| OrderedReality | 3f943d3e44cb30998e58b03fe068a4a4f69305a2 | 4 |
| MassInvertible | e18260533855f8ba3f089e6e819b50944f174cbb | 7 |
| VacuumSign | 8fe6590963aea13665f129dd60fecac8a6b5d2f1 | 4 |

**Inputs.** I checked the definitions against
[ActualFiniteSU2OverlapU01.lean](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean)
**9287938d111acdb9cd5f71a1e66870e27af6f243**, in particular lines
45–46, 76–128 and 133–174, and the sign convention of
[measure and chiral §§1–3](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13**. The Lean result uses
the actual equal-sided, four-axis antiperiodic spin lattice. The
earlier temporal-seam note supplies the common local algebra.
The U01 finite input and admitted spectral directories have trees
**1c063f8c5f788656b0dcb5568954df15ffc997f4** and
**8d6ae047d132a0004c469ac8509638cc41de5b25**.
The [earlier ordered algebra](ordered_review.md) has input tree
**838d80805af518cad8ab8b00017ebfc9815ccbec** in this directory.

**Orientation.** The first six local indices put spin one before
spin zero for each color, and the final six put spin two before
spin three. With $C=-J\Gamma$ all six entries in that order are
$+1$. I count nine inversions locally. The permutation is repeated
on $n^4$ sites, an even number for even $n$. An even starting
index and its successor stay in the same 12-slot site. Thus
paired_eval applies in the physical site/spin/color ordering,
giving the literal vacuum one at unit mass. In the conjugated sum
each spin sign occurs once, and left composition by the flip
contributes its permutation sign. Evaluating the same transformation
on the unit-mass matrix identifies these factors without any
division by the vacuum being tested.

**Actual matrices.** The flip with signs $(1,-1,1,-1)$ acts on
spin only. I checked the gamma and grading entries, the real
adjoint shifts including the wrap signs, and cancellation of
the two intermediate signs under multiplication. On
$\mathrm{gaugeDensity}(\beta,U)\ne0$ the U01 summability theorem
licenses the closed-limit step. Its spectral sign theorem gives
both self-adjointness and square one of the actual polarity $P$.
For every real $m$, $T=\Gamma D_m$ is Hermitian and obeys
$\bar T=JTJ^T$. Consequently $(-JT)^T=JT$. This proves skewness
of the actual Majorana matrix and the same spin convention gives
the reality calibration for its ordered polynomial.

**Mass continuation.** On the same nonzero gauge-weight set
$V=\Gamma P$ has $V^*V=1$. For $m>0$ the factorization
$$
 D_m=\frac{1+m}{2}\left(1-\frac{m-1}{1+m}V\right)
$$
has a perturbation of operator norm strictly below one, including
$m>1$. Invertibility follows before applying the Pfaffian
criterion. For positive even $n$ the ordered vacuum is nonzero
exactly when $D_m$ is a unit. At fixed admitted $U$, its real
part cannot cross zero on the positive interval joining $m$ to
one, by reality and continuity of the finite word. This gives
strict positivity for $m>0$ and nonnegativity at $m=0$. The
argument uses a mass path on each draw and retains singular
massless configurations.

**Independent replay.** I checked the project manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683** and the package
revisions, including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I compared the 19 U01 and 11 earlier U02 source files with the
pinned Git objects and reused only their compiled XuGap modules.
In a fresh temporary directory I extracted the eleven new files
from the reviewed commit under XuGap. The Lean search path was
this directory followed by the pinned package build paths.
With Lean 4.19.0 (6caaee842e94) I ran these commands serially.

~~~~sh
lean --version
for mod in ChargePairs SitePacking ChargeOrientation MonomialVacuum \
           RealStructure SpinReality RealPolarity HermitianMass \
           OrderedReality MassInvertible VacuumSign
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eleven compilations succeeded. I matched all 68 theorem names
to the 68 public axiom reports. Only propext, Classical.choice and
Quot.sound occurred. Independently, a NumPy check on $2^4$ sites
with four antiperiodic axes checked the charge orientation,
skewness, spin reality and vacuum sign at five masses for each of
three link choices. The flat case with adjoint holonomy
$\operatorname{diag}(-1,-1,1)$ in every direction gave eight
massless zero modes and a vanishing vacuum. These finite checks
test signs and singular cases only.

**Scope.** There is no assertion of strict positivity at every
massless draw or of a sign at negative mass. A nonzero integrated
massless denominator still needs positive gauge weight and
nonvanishing on a set of positive Haar measure. Complete sector,
flag and normalized contact statements, U02 completion and limits
are outside the reviewed modules.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
