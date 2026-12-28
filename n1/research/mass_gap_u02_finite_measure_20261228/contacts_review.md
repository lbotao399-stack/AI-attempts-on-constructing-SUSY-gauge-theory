# Review of the finite vacuum law and one physical equation insertion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, supporting evidence for Xu U1.U02.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT within the finite scope below.** I reviewed the nine new Lean modules
from **899908736aa9aeb2c85b2e80847705911a95a008** through
**5e120a22622ed076785fbe1f4823ec26410277df**. The U02 directory changed
from tree **da6972e489a46f7c71ce4aa8c9b37d08c32bb27a** to
**2f0b163572ff6546c650aa7b0d57cbd23a59621f**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| VacuumLaw | 6957899349634fa91f3544cad839fa0044628b4a | 8 |
| VacuumSupport | 39dc6799d7b633125b2e26376f13b7d7849a486f | 5 |
| PhysicalContact | 2cde7781704bbbb0e31cdf5971bb26dc55d23159 | 5 |
| EquationUnits | 5b0d9706c5242f8e68248e66a1b423fd94c22ea0 | 6 |
| SourceInsertion | 28003e29b0b7140c7403c591f36ff27d33389fc9 | 4 |
| SeparatedEquation | 7972ebb74085d5eed87ba844761e39e3e911a8de | 3 |
| IntegratedEquation | b5fc910587540a87794f820f3e78093258401cd8 | 3 |
| LinearRows | 18f463291cf53d8b53aa967f8334e72d02d7eb77 | 4 |
| AlternatingRows | e49d24df55267cca850a588ec1945a520d3a1b3c | 6 |

**Inputs.** I compared the definitions of the source, ordered word, charge
and physical rows in the [U01 input](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4** with the
[admitted spectral input](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and the prior
[ordered algebra](ordered_review.md), [vacuum sign](vacuum_review.md)
and [positive denominator](partition_review.md). I checked the
mixed sign against [physical contacts (1)](../overlap_adjoint_20261205/physical_gluino_equation_contacts.md)
**300320df98048a49fc8316a4abe5372381745765** and the bare $h=1$ powers
against [joint kernel (1)–(2)](../overlap_adjoint_20261205/overlap_joint_kernel_dec24.md)
**50907fe5a28c16106122195226200267b9c534e8**. The present claims use the
massless U01 regulator at a single finite stage.

**Measure.** Write $\rho$ for the gauge density, $p_0$ for the oriented
vacuum, $W$ for fieldWord and $Z$ for the original positive partition
function. The continuous real weight $w=\rho\operatorname{Re}p_0$ casts
to $\rho p_0$. Compact integrability, nonnegativity and $\int w=Z$
justify the probability law with density $w/Z$ against link Haar.
Here support means the pointwise positive locus, precisely
$\rho\ne0$ and actualD a unit. This holds almost surely under the
vacuum law. Topological support can include boundary zeros.

For insertions the Haar density remains $\rho W/Z$ at **all** links,
including $p_0=0$. The proof never divides by a local vacuum. Continuous
rows, or rows agreeing with continuous representatives wherever
$\rho\ne0$, give integrable source densities. The split over a measurable
set and its complement requires integrability. The unrestricted
equalities for vacuum_marginal, source_integral, source_contact_integral
and contact_observable use Lean's total Bochner integral, which takes
value zero on nonintegrable integrands. These identities alone cannot
supply integrability for arbitrary gauge-dependent tests.

**Signs and units.** Reindexing by slotOrder preserves products with
the actual matrix, the bilinear dot product, append order and updates.
For $A=CD_m$ at $\rho\ne0$ the skew contact gives, for every degree,

$$
 W(F,u,zA)=(z\cdot u)W(F)
   -\sum_j (z\cdot F_j)W(F[j\gets u]).
$$

The minus sign is uniform because the replacement stays in the original
slot. At zero mass $z=a^{3/2}g(-C)$ gives the exact physical equation
row $zA=a^{3/2}gD$ by $(-C)C=1$. With $u=a^{5/2}f$ the contraction is
$a^4 g C^{-1} f^T$ without conjugation. At degree two the raw word with
the equation last has the equation-first left-source sign because the
swap and U01's left-source conversion each supply one minus. Higher
degrees above refer to the raw ordered word. The contact needs no
inverse of $D$. At $\rho=0$ all weighted terms vanish directly.

The sufficient separation test excludes simultaneous support in the
same site and color, across all spins, between $g$ and each earlier
row including $u$ wherever $\rho\ne0$. This uses the support of $C^{-1}$
in the contraction and makes no locality assertion for $D$. For constant
bare tests the normalized pair follows from the probability law.
For any finite list of deterministic physical gluino tests the integrated
recurrence uses integrability of every replaced list before subtracting
or distributing the sum. The general gauge-dependent identity keeps a
single combined integral.

**Degree.** For any $N>0$ and complex matrix the raw word defines
an alternating multilinear map of its source rows. In the balanced case
$k+2r=N$ the prefix swap preserves the paired factors and reverses
orientation for two distinct prefix positions. Equal rows thus give
zero. This includes $k=N$. Wrong parity and $k>N$ give zero by
definition. Dependence and the permutation sign follow for the
pointwise word.

**Independent checks.** In a fresh directory I reused the compiled
19 U01 and 30 earlier U02 modules after comparing their sources to both
commits. I extracted the nine new sources directly from Git. LEAN_PATH
contained the temporary directory followed by the pinned package build
paths. I checked package revisions against manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683** including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. With Lean 4.19.0
(6caaee842e94) I ran serially

~~~~sh
lean --version
for mod in VacuumLaw VacuumSupport PhysicalContact EquationUnits \
           SourceInsertion SeparatedEquation IntegratedEquation \
           LinearRows AlternatingRows
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All nine compilations passed. I matched all 44 theorem names and
axiom reports with only propext, Classical.choice and Quot.sound.
In a separate exterior-algebra calculation on four and eight slots
with $D=(-C)A$ for small skew matrices, I checked 456 scaled
recurrences through degree $N+2$, including 40 nonzero answers with
zero vacuum, 330 disjoint tests and 80 basis pairs. These are finite
algebra controls only.

**Limits.** This review covers one final equation insertion, the stated
vacuum probability law and raw row identities. It establishes no
full sector or flag treatment, multiple-equation subtraction, general
integrability, cutoff-uniform bound, continuum limit or mass gap.
It does not complete U02.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
