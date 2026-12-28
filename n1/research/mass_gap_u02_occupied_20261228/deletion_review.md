# Review of leading coefficients, signed deletions and contact matchings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the pointwise finite statements below.** I reviewed
the twelve new modules from **54548f95a42fb5cef0e144ce9f4cdc9513695d70**
through **65c85a7c39987eb2b41107ce11e62a9b1d82a1e3**. The occupied
directory changed from tree **f50261f45367c674cf13a62dbbeb4d206f4a17c7**
to **e8db2161b1df8cb3ffe8eb084f182bd099cd0ebd**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| LeadingContact | 2fed4d55ad805c3e32bbe2bd57a3b384c0f784d8 | 7 |
| LeadingDegree | 40883a7bd2850f36a74666d671162bad21a3456f | 7 |
| ZeroModeSupport | 49bd6a94087d843adcd1eaa7477140691476c97a | 5 |
| LeftDeletion | 5ae91d38569a152563c76961516f706178ec473f | 6 |
| DeletionRule | 2ad59bf3897a6216231d0e0c9ef88112e900eeda | 4 |
| CenteredFields | aadc670823924a937158639866d667e0fabde1d5 | 6 |
| EquationDeletions | 0cbf5e430726ffc3a14d2dc3b91be79038a90614 | 6 |
| ContactRecursion | 36f9a5488549f51895cce8bccbf7feca0a88677d | 5 |
| WordSupport | ba381673b7717df87b940ea90ec24c8a9007c49b | 7 |
| DeletionSupport | 65f504cbef98fafea0cd8de28d819f97b9c2fc4c | 6 |
| ContactMatch | e62eefb0af155901602a366b445abd4b84672a00 | 3 |
| PhysicalMatch | 6e23e55f06a54cb5b246e1cd10ea7d080be05d09 | 5 |

**Inputs.** I checked the [U01 regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral inputs](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**.
I inspected [kernel rows](../mass_gap_u02_finite_measure_20261228/KernelRows.lean)
**2c760251651911cfa4cbeba894e016af5ce4ef0c**,
[mode saturation](../mass_gap_u02_finite_measure_20261228/ModeSaturation.lean)
**5288e9f71fd6874cf870a99412283043776aced1**,
[equation units](../mass_gap_u02_finite_measure_20261228/EquationUnits.lean)
**5b0d9706c5242f8e68248e66a1b423fd94c22ea0**,
[centered equations](CenteredEquation.lean)
**4fa1b67656fc686a6f1c6c984f421085b2f0ea1b**,
[contact transport](ContactTransport.lean)
**cb7d34f94a0ad14ce312b76112cb2de6e562bc78** and
[bare coefficients](BareCharacteristic.lean)
**c7b04ad6ac4a5f5a9b958a5d7dbd364c808b99f6**.
The signs agree with [occupied words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** with its
[erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4**.

**Leading degree.** At fixed links with $\mathrm{gaugeDensity}(\beta,U)\ne0$,
write $D$ for the massless half-overlap, $A=CD$ and
$q=\dim_{\mathbb C}\ker D$. The physical regulator keeps the original
$12n^4$ slots and four antiperiodic spin seams. Each right deletion drops degree
by one, including annihilation on the empty blade. A ket vanishing
below $q$ therefore contributes zero through degree $q$ after
precomposition with two deletions. This proves invariance there
under each unit-constant contact factor. The product induction
preserves the vanishing hypothesis at every step.

The first nonzero centered source degree is exactly $q$. For $q$
rows $f$ nonvanishing is equivalent to injectivity of their bilinear
tests on the actual kernel. With such an $f$ and arbitrary $q$ rows
$g$, the change of amplitude is the determinant of
$(d_i\cdot g_j)_{ij}$. Here $d_i$ are the ordered cofactor rows
normalized by the nonzero leading field coefficient on $f$ and
$d_i\cdot f_j=\delta_{ij}$. Both source coefficients carry
$(-i)^q$, so there is no extra determinant sign. At $q=0$ the empty
determinant is one. The formula does not require a nonzero vacuum
on singular fields.

**Support at arbitrary degree.** If $Dz=0$, skewness gives
$z^T A=0$. The undivided field equation implies that right
contraction by $z$ has zero reading. This persists under the
contact actions and the tilt. If $z$ misses every row of a
nonzero blade, applying contraction to that blade with an appended
coordinate $e_i$ yields $z_i$ times its reading, so $z=0$.
Thus every nonzero raw or centered reading, in either order,
has even degree between $q$ and the number of slots and detects
all modes. Above $q$ these are necessary tests only.

**Equation signs.** Denote right append and contraction by $R,L$.
Deletes with parameters $u,z$ means $V R_u=-V L_z$. Prepending
$u$ gives left deletion because $L_z$ anticommutes with parity.
With the spectator positions numbered from zero the summand is

$$
 (-1)^i(z\cdot f_i)\,V(f_0,\ldots,\widehat{f_i},\ldots,f_{m-1}).
$$

Placing the equation last multiplies this by $(-1)^m$. I checked
the positive exponent and the phases on both sides of the tilt.
The deletion row depends on which coefficient is read.

| Inserted row | Field order | Left-source order |
|---|---|---|
| Raw $bCD$ | $-b$ | $b$ |
| Centered $fD$ | $f(1-D)C$ | $f(1-D)C^{-1}$ |

For the physical raw equation $b=a^{3/2}gC^{-1}$. With a smeared
field $a^{5/2}v$, the first spectator thus contributes
$-a^4(gC^{-1})\cdot v$ in field order. The centered kernel keeps
the displayed matrix order. The direct contact maps raw fields
to centered fields and centered sources to bare sources. Passing
through the tilt exchanges it with its inverse.

**Cuts and matching.** Each nonzero cut must have nonzero local
pairing and pass the support tests on the remaining ordered list.
The sum can therefore be filtered by these tests. For a single cut
leaving degree $q$ the converse holds for the original field and
the centered source. No converse for the full sum is used.

In the contact recursion a retained head precomposes the original
ket with left multiplication. A deleted head $u$ paired with tail
position $i$ contributes $-(-1)^i (uC)\cdot f_i$ in the direct
product. Each step shortens the list and preserves occurrence
order, including for duplicate rows. A nonzero transported reading
therefore admits a matching with a nonzero residual subword
whose degree differs by twice the pair count. The two physical
directions are bare source to centered source and centered field
to original field. Pairwise vanishing of all charge pairings
leaves the word unchanged. Coordinate contacts require equal site
and color, and a nonzero pairing of chiral lines requires equal
chirality. This latter condition concerns the charge pairing alone.

**Replay.** I compared 19 U01, 96 finite-measure and 98 earlier
occupied sources to both commits and the previous clean build,
then reused those compiled imports. I extracted the twelve new
sources from Git into a fresh overlay first on LEAN_PATH. Package
revisions matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in LeadingContact LeadingDegree ZeroModeSupport LeftDeletion \
           DeletionRule CenteredFields EquationDeletions ContactRecursion \
           WordSupport DeletionSupport ContactMatch PhysicalMatch
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All twelve compilations passed. I matched 67 distinct theorem
names to axiom reports confined to propext, Classical.choice and
Quot.sound.

**Independent checks.** Gaussian rational calculations in 49
eight-slot models covered nullities zero through eight in steps
of two. I checked 196 leading determinants, 50,176 support and
deletion cases at both ends, and 25,600 individual saturated
cuts. In a nullity-two example a repeated spectator produced
two nonzero saturated cuts of opposite sign in each of the
four conventions. Across 1,152 ordered contact expansions,
128 nonzero readings required an erasure and 200 zero readings
contained nonzero summands.

For a numerical side-two comparison I used direct augmented
Pfaffians on flat, weakly perturbed and commuting holonomy links.
The 96 deletion cases tested both ends, including the physical
spacing factors. I also compared seven changes of the leading
test in the numerical nullity-eight case. The maximum absolute
discrepancy was below $2\cdot10^{-15}$.

**Limits.** The determinant criterion is exact at saturation.
Individual witnesses and support tests allow cancellation.
This review makes no assertion about integration, uniform
estimates, continuum limits or supplier status.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
