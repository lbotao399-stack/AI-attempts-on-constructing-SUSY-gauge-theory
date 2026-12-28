# Review of exact mode saturation and the finite Haar decomposition

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, supporting evidence for Xu U1.U02.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT within the scope below.** I reviewed the eleven new Lean modules
from **5e120a22622ed076785fbe1f4823ec26410277df** through
**0d8a8e01643fa4ca8f8c1e2c6bad5fb9dda78013**. The U02 directory changed
from tree **2f0b163572ff6546c650aa7b0d57cbd23a59621f** to
**6482ccd3785c5e21326483598d7a23d8da38fe5e**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| FirstWord | 4e9fd068cb3705a3ea4ed5d5a3b4dc0a36f75435 | 5 |
| KernelRows | 2c760251651911cfa4cbeba894e016af5ce4ef0c | 8 |
| ModeCount | 7b24d3e14feb86ddbe9ba9a77b03d469ae812151 | 5 |
| FrameDeterminant | 5cc468168d7eabee4a7dc0d5ba4bcd230a8ec752 | 1 |
| RadicalRestriction | e5be032567164d38c71fd3e21e3320b45db8c19e | 3 |
| SaturatedWord | 437f81b248b411b81af0c342f6556fb8aa74578d | 4 |
| PhysicalModes | 6335498f7e70e7a79ba8a41d991a9ebc46c148b6 | 6 |
| ModeSaturation | 5288e9f71fd6874cf870a99412283043776aced1 | 6 |
| ModeSector | 8535eacedd21230be12dc01d233e400d4455fd75 | 7 |
| SourceDomain | a2187ff57cef6a36b9add79af9630e6ad82615cb | 7 |
| SectorSum | e72ab707b6eb83d3b2cdb1e02febb7a5e2a77b2f | 6 |

**Inputs.** I checked the [U01 definitions](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**, the
[admitted spectral and continuity results](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and the earlier
[algebra](ordered_review.md), [vacuum](vacuum_review.md),
[partition](partition_review.md) and [row and contact](contacts_review.md)
inputs. The comparison to [measure §4](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13** concerns the ordered
field polynomial. The finite geometry here has all four spin seams
antiperiodic as in U01.

**Leading degree.** Let $W$ be the raw ordered word for a skew matrix
$A$ on a positive even number $N$ of slots. A first nonzero degree $k$
exists because the ordered coordinate frame has top word one. Parity
makes $k$ even. At this degree, replacing any slot by a matrix row gives
zero. Swapping to the last slot reduces this to the undivided contact
with words of degree $k-2$. For $k=0$ there is no slot to replace.

Choose $F$ with $w=W(F)\ne0$ at that degree. For each slot $i$, set
$d_i(b)=W(F[i\gets e_b])/w$. Multilinearity evaluates $d_i\cdot u$
by replacing slot $i$ with $u$. Alternation gives $d_i\cdot F_j=\delta_{ij}$,
and skewness converts the row replacement result into $d_i A=0$.
For every $z A=0$ the kernel contact against arbitrary $u$ gives

$$
 z=\sum_i(z\cdot F_i)d_i.
$$

Thus the proof gives both inverse maps between the radical and
$\mathbb C^k$, including the empty and full cases. Restricting each
test to the radical suffices at this degree. Applying the alternating
map to the resulting frame coordinates gives

$$
 W(G)=w\det[(d_i\cdot G_j)_{ij}].
$$

The determinant uses bilinear pairing and column $j$ for test $G_j$.
The reciprocal of a proven nonzero leading word only builds a pointwise
dual frame. No measurable choice of frames is needed for integration.

**Physical interpretation.** On $\rho=\mathrm{gaugeDensity}\ne0$,
undoing slotOrder turns the left radical into the column kernel by
ordinary transpose and skewness. Cancelling the invertible charge in
$A=CD$ leaves the kernel of U01's actual massless half-overlap $D$.
The sector label is its complex dimension $k$, even and at most $12n^4$.
At degree $k$ the word is nonzero exactly when evaluation by the test
rows is injective on that kernel. Every lower degree vanishes. At higher
degree injectivity remains necessary and can be insufficient. For example,
take six slots with only $A_{34}=A_{56}=1$ above the diagonal. The rows
$e_1,e_2,e_3,e_5$ detect the kernel but give zero, whereas
$e_1,e_2,e_3,e_4$ give one.

**Measurability and integration.** A fixed witness to an active degree
persists on an open set by continuity of $\rho W$. Removing all earlier
active degrees gives the measurable count sector. These sectors are
disjoint and exhaust $\rho\ne0$. Sector zero is exactly the positive
vacuum-density locus and has full vacuum law. This says nothing about
Haar nullity of the other sectors.

The source domain requires a continuous representative of each row
agreeing wherever $\rho\ne0$. The U01 polarity extension agrees there,
and the gauge factor kills the difference elsewhere. This proves
continuity and integrability of the weighted density, including under
the stated row updates and physical equation insertions. More generally,
for any integrable source density, measurable indicators permit the
finite sum over $0,\ldots,12n^4$ to pass through the Haar integral.
Each term keeps the original denominator. Odd sectors and sectors
above the degree contribute zero. The detection equivalence for an
exactly saturated density is pointwise. A sector integral can cancel.

**Independent checks.** In a fresh directory I reused the compiled
19 U01 and 39 earlier U02 modules after comparing their sources to
both commits. I extracted the eleven new sources from Git and set
LEAN_PATH to the temporary directory followed by the pinned package
build paths. I checked package revisions against manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. With Lean 4.19.0
(6caaee842e94) I ran serially

~~~~sh
lean --version
for mod in FirstWord KernelRows ModeCount FrameDeterminant \
           RadicalRestriction SaturatedWord PhysicalModes \
           ModeSaturation ModeSector SourceDomain SectorSum
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eleven compilations passed. All 58 theorem names matched their
axiom reports using only propext, Classical.choice and Quot.sound.
An independent exterior-algebra calculation over Gaussian integers
used 24 congruences of four- and eight-slot forms, 18 singular.
It checked 1,788 lower-degree coordinate words, 78 cofactor directions,
144 saturated comparisons and the six-slot example above. These
finite examples test the algebra only.

**Limits.** The split is by exact nullity on the admitted set.
This review does not establish an index classification, nonempty
singular sectors at any chosen geometry, a general flag treatment,
estimates uniform in cutoff or volume, or U02 completion.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
