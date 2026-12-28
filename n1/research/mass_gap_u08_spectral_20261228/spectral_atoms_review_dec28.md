# Independent review of the original centered source at a marked singular height

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap, XuGap U1.U08 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC.

**ACCEPT for the finite pointwise statements below.**
I reviewed only the sixteen new Lean modules from
**0cb437dc2da7dcbbeb1d0bd0175be14a14345cd4**
through **3c02e41fc51d1e45a418f3524ad212a43beb98c5**,
repository tree **ef926ecc3eb1496ceb5c8c912f9f8a283cc3820e**,
spectral directory tree **1ea3a66bb40ceabd4ff3ab16e431b9be2b0e38ec**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| SingularGram | 32defd887f13d189f758c28ee430660bc15cdbec | 9 |
| ExactFibre | 3c7dd788e189bf8e701c59960f277f3547f27943 | 10 |
| DiagonalFibre | 542c366dd07dc1d329f6f0fe00d99a2d7002f130 | 3 |
| PhysicalResolution | f488c6831d0a21b1690f7d43036be3d71ec19097 | 8 |
| ProjectedInverse | ada925413d11a8a9a238581d5a94a4f0bdcb61b2 | 8 |
| CenteredGain | 20bd3a9aa3c48ebf321752a3035d1f64dde7e4f2 | 5 |
| AtomCharge | 2b8c99b05edb14804c7ef811a9e4363065252fab | 9 |
| RowEnergy | ab6fe0418bdf6ef2579f773ed71d78dce6e181bc | 14 |
| SpectralBessel | 362d8ffb8427b2b2e8f04b69a0c7bd101fa212ac | 7 |
| AtomEnergy | bf265b82eb75b5e18c960c4a2b26dd67961cc79d | 9 |
| HeightChirality | ed9d32be001e6acdb8dcbebf56a50825aac15103 | 7 |
| SharpPair | ab10efe0881d373feb45c73ed915624b93904246 | 7 |
| CutMultiplier | f6276f74ad09dfb6ec88964e5db6a111232c0f14 | 5 |
| WordResponse | 0f94e4009510e1d4527477b9b7c66c1889191698 | 5 |
| HeightDeletion | 6e817318a3445950d901a86b86a23870ba770a38 | 2 |
| MarkedRemainder | c48bac4fb3bf9a806625361af1ce4bcde07725a9 | 4 |

I compared the pointwise mathematical statements with
[Edges (1)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2947ddc284c968fcac25f5bdc8f4622e4ec9a10c/n1/research/overlap_adjoint_20261205/overlap_window_edges_dec28.md)
**075f21161c9518960b90aede9aac5b3ad52c527c** at
**2947ddc284c968fcac25f5bdc8f4622e4ec9a10c** on the
overlap workstream. The written source is a comparison target.
The formal inputs are the earlier XuGap modules in this workstream.
I checked the U08 criterion in the
[rubric](../mass_gap_h1_u1_progress_20261228/rubric.json)
**0b67192d241375244337a3e386cc60c5669e796a**.

## Inputs and scope

* U01 finite regulator tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**
  and admitted spectral tree **8d6ae047d132a0004c469ac8509638cc41de5b25**.
  The [actual slots and overlap](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean)
  **9287938d111acdb9cd5f71a1e66870e27af6f243** use all $12n^4$
  coordinates, periodic gauge links, four antiperiodic spin seams,
  $C=-J\Gamma$ and $D=(1+\Gamma\,\mathrm{polarity}(H_W))/2$.
* U02 finite measure tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**.
  The [projection witness](../mass_gap_u02_finite_measure_20261228/AxialKernel.lean)
  **ceb0cfcc2e81c2493864558f4d3ac0d12de35c29** gives an inverse
  on the complementary subspace.
* U02 occupied tree **46f7ecfadb6482d1f6b9e0a8e767e07d6db476ec**.
  I traced the [source](../mass_gap_u02_occupied_20261228/BareCharacteristic.lean)
  **c7b04ad6ac4a5f5a9b958a5d7dbd364c808b99f6**,
  [occupied identification](../mass_gap_u02_occupied_20261228/OccupiedCharacteristic.lean)
  **3a60bbf89c1655d4ec05e6ec6825342da5b8c2ab**,
  [ordered deletion](../mass_gap_u02_occupied_20261228/DeletionRule.lean)
  **2ad59bf3897a6216231d0e0c9ef88112e900eeda**,
  [equation kernel](../mass_gap_u02_occupied_20261228/EquationDeletions.lean)
  **0cbf5e430726ffc3a14d2dc3b91be79038a90614** and
  [word support](../mass_gap_u02_occupied_20261228/WordSupport.lean)
  **ba381673b7717df87b940ea90ec24c8a9007c49b**.

The physical identities apply at nonzero side on the nonvanishing
region of the U01 Wilson and collar density. The identification with
the normalized occupied wedges uses the prior even-side hypothesis of
the physical regulator. The gauge-density condition allows the
massless vacuum Pfaffian to vanish. There is no assumed lower bound on
a positive singular value, rank restriction or index congruence.

## Spectral conventions

The Hermitian matrix used for the square is $\Gamma D$.
Its square $B=D^\dagger D=DD^\dagger$ satisfies
$2B=D+D^\dagger$. For $s=c^2$ write $P_s=\mathrm{atom}(U,s)$.
The two annihilation conditions and
$1-P_s=(B-s)G=G(B-s)$ imply that the range is the **entire**
kernel of $B-s$. The commuting witness excludes a proper subspace
at a repeated eigenvalue. The image of the squared Hermitian
eigenvalues supplies a finite resolution, grouping both signs and
all multiplicities. A resolving set may include values with zero
projector. All omitted projectors vanish.

At $s>0$ put $R_s=s^{-1}P_sD^\dagger$. Both products with $D$
give $P_s$, and the two kernels are
$$
 L_s=(R_s-P_s)C^{-1},\qquad G_s=P_sC^{-1}.
$$
The transpose identity $P_s^TC=CP_s$ and the charge identities
make both forms skew. Chirality anticommutes with the first and
commutes with the second. The corresponding right row Gram matrices
are $(s^{-1}-1)P_s$ and $P_s$. Thus a unit-height centered line
vanishes. The contact includes $s=0$. The value of `lineAt` at
zero lies outside the centered propagator prescription. Lean's total
reciprocal gives $R_0=0$, so the literal expression would be
$-G_0$. The positive-height hypotheses in the estimates exclude it.

The norm is the square root of the sum of squared moduli,
with no volume factor. The bilinear pairing has no conjugation.
The proof uses the conjugated second row for its Hermitian
estimate, and skewness to project the second endpoint of a
line. Parseval for the full resolution and Bessel on arbitrary
finite subsets give the three estimates of Edges (4), including
the column of responses at all original coordinates. No factor
counting eigenspaces appears. The profile cap is $H$, the slope
is $K=H/(ab)$ for Edges (3), and the sharp threshold is
$\delta=ab$ in $c=\sqrt{s}$, with equality on the high side.

## Deletion and absolute bound

Let $W$ be the centered left-source reading. Substituting $xR_s$
in the U02 centered equation gives deletion at $xP_s$ with row
$xR_s(1-D)C^{-1}=xL_s$. This uses the equation on the full
exterior algebra before selecting the word. For a spectator
list $l$ indexed from zero, put $A_s(x,y)=xL_sy^T$. I obtain
$$
 A_s(x,y)W(l)=W(xP_s,y,l)
     +\sum_i(-1)^i A_s(x,l_i)W(y,l_{\widehat i}).
$$
The sign comes from moving the second-position subtraction
to the other side. For $x=h$, $y=f$ and even length, moving
$hP_s$ to the end and $f$ past the remaining spectators,
then using skewness, gives Edges (2) in its stated order.
For odd length all these centered coefficients vanish on
the physical regulator. The proof accommodates repetitions
and compulsory zero modes on the other slots.

For the profile $w$ on a finite positive set, marked_price
then gives
$$
 \|W(l)\|\sum_s |w_s A_s(x,y)|
 \le \|x\|\left[
 H\left(\sum_j |W(e_j,y,l)|^2\right)^{1/2}
 +K\sum_i\|l_i\|\,|W(y,l_{\widehat i})|
 \right].
$$
Only the replacements pay the inverse-height slope.
All word readings are undivided. In particular the
estimate makes sense when the vacuum or the spectator word
vanishes. None of these costs assumes the desired integrated
source estimate.

## Independent replay and diagnostics

I extracted the pinned sources with git show into a fresh
scratch directory. I checked the 250 previous source files
against the earlier review build and verified that the four
input trees agree at both commits. I reused their compiled
imports. The package revisions matched manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in SingularGram ExactFibre DiagonalFibre PhysicalResolution \
           ProjectedInverse CenteredGain AtomCharge RowEnergy \
           SpectralBessel AtomEnergy HeightChirality SharpPair \
           CutMultiplier WordResponse HeightDeletion MarkedRemainder
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All sixteen passed. I matched all 112 distinct theorem names
to reports with only propext, Classical.choice and Quot.sound.
The reports agree with the author's per-module logs.

I also ran in-memory scripts with
`OPENBLAS_NUM_THREADS=1 python3 -I -B -W error -`.

* NumPy seed 281808 used explicit creation and removal
  matrices for 81 paired choices on eight spin coordinates,
  covering all even ranks and nullities. I tested spectator
  lengths zero through nine, including 162 repetitions.
  The 1,280 front and 1,280 end expansions agreed to within
  $5\cdot10^{-16}$. There were 68 nonzero marked products
  at zero vacuum. All 5,670 sharp and 5,670 tapered marked
  inequalities passed, as did the replacement bounds.
* I built the four-seam side-two Wilson matrix on 192 slots
  with constant diagonal links of phases $0,\pi/4,\pi/4+0.01$.
  The numerical nullities were $0,8,0$. Direct bordered
  Pfaffians with the centered contact and kernel dual rows
  checked the isolated term, including at nullity eight
  (seed 281809).
* Double precision failed a fixed $10^{-8}$ projection
  transpose tolerance on nearly coincident spectra. For
  three perturbed link fields (seed 281810) the largest
  residual reached $3.8\cdot10^{-5}$. Multiplying each
  residual by its nearest squared-height spacing gave less
  than $5\cdot10^{-15}$. A separate test of constant
  noncommuting links (seed 281811) exposed distinct heights
  within the original $10^{-10}$ clustering tolerance.
  Recomputing these constant-link examples in opposite
  Fourier blocks at 65 decimal digits with mpmath checked
  144 matched levels. The largest projection transpose and
  line skew discrepancies were below $5\cdot10^{-56}$.
  The formal proof uses exact eigenspaces. The numerical
  tests provide no certification of a finite clustering rule.

**Limits.** This review covers one marked centered line and
the elementary contact estimates. It does not establish a
measurable choice of the spectral data, integrated control of
the response and replacement terms under the original law,
a multi-line contact expansion, uniform shrinking-window
estimates, Edges (5)–(6), U08 completion or a mass gap.
The next analytic requirement is to control those response
and replacement costs for the actual source rows and their
common history. No grading or external refereeing.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
