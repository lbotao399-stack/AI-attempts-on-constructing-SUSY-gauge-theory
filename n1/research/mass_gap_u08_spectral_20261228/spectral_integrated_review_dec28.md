# Independent review of finite spectral variation on the original link integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap, XuGap U1.U08 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC.

**ACCEPT for the finite statements below.** I reviewed the
eighteen new Lean modules from **3c02e41fc51d1e45a418f3524ad212a43beb98c5**
through **097a3ed2f876e72441cccdf824c29d643b9884e1**,
repository tree **c2b032795f16478de4918efa2a74c146ae427a7a**,
spectral directory tree **25369b1025bfe85b78fdb5105c9fbdd43f78132f**.
The latter revision includes **41714554e4f10560d4781fec0440ac6c16dc80f9**.
The earlier spectral directory tree is
**1ea3a66bb40ceabd4ff3ab16e431b9be2b0e38ec**.
I verified the [first review](spectral_atoms_review_dec28.md)
**ea7ae305b64aefcf2cd0342e57b3402f5121d831**
and used its conventions for $s=c^2$.

| Lean module | Git blob | Theorems |
|---|---|---:|
| WordPairSquare | 8de24089cd72acb699c53c0c9fbc09f526a23ca5 | 8 |
| PairRadicals | 65b87c66a7ad5601730c1785864c9feee9df53d6 | 6 |
| PairTrace | c3570fb724b11bb8f4f948849e2bc73100af996e | 6 |
| OriginalEnvelope | c0860210924f2e2d10742718ffdd0fc0e4b6cb2b | 5 |
| IntegralRadical | f166f19733de318344a0910c904df1389a61d606 | 3 |
| PairIntegration | c678a9f60ca657feffc96961cf0d1437a31924c8 | 4 |
| PositiveBudget | d75b2b5ebe0d00bf9383941cc2b748f412698892 | 6 |
| ProjectedClosed | 6fa6a382843717f2a655d0dfef12cbfb3585bc5b | 6 |
| MeasurableProjection | 415c08e68ebc67bcda134f6f6f261c143e39c89e | 5 |
| SupportedHeight | 1efbb75341a7c750fbdb0a3d966e4054943673d9 | 4 |
| OriginalBorel | f9a3ee9bc4bd7f69cfe5cb0875f44b3da6adc8ac | 6 |
| ActiveSpectrum | a21e4768865e5528a4b733b2667a977efb4df285 | 5 |
| FiniteSweep | 706da5c6ce5f6a8d104c31634648963dcfdde133 | 7 |
| BorelHeights | fa9b2e779bedef7f48601351db0820220a916814 | 3 |
| BorelSweep | 6157431bc2d8e06e786cca2c700e17cb77debf68 | 3 |
| BorelTotal | c9a571436d8daa64026b96da5aeed089d289f4b1 | 4 |
| BorelWords | 496f3e88265be6684012c389227caa78c4a51791 | 6 |
| CenteredVariation | 3b599737165bd5ecbed92852b967d2ce360cfb6e | 6 |

## The bound checked

For the fixed U01 regulator write $\mu$ for product Haar,
$\rho$ for the Wilson and collar density and
$h=\rho/\mathcal Z$ for the source factor. Here
$\mathcal Z=\int\rho\,p_0\,d\mu>0$ is the original vacuum
denominator. The four spin seams are antiperiodic, gauge links
periodic, mass zero and the side even and positive. Let $W_U$
denote the centered left-source coefficient and $P_U(A)$ the
nonnegative complete-pair reading. For the restriction to $S$
write
$$
 M(A)=\int_S h(U)P_U(A)\,d\mu,\qquad
 T(A)=\sum_{i\in\mathrm{Slot}} M(e_i::A).
$$
Here $M(e_i::A)$ prepends a full signed chiral line with its
partner. Every one of the $12n^4$ coordinate choices is used.
In particular, replacing the sum by one representative per
partner pair without a multiplicity correction would change
the bound.

In CenteredVariation the theorem integrated_variation proves
integrability and
$$
 \int_S h(U)\sum_{s\in\mathrm{heights}(U)}
   |W_U(x(U)E_s,l)|\,d\mu
 \ \le\ L\sum_{A\sqcup B=l}
 \big(\sqrt{T(A)M(B)}+\sqrt{M(A)T(B)}\big).
$$
Here $E_s$ projects onto the whole eigenspace of $D^\dagger D$
at $s$. The sum over $A,B$ assigns each occurrence to one of
two ordered sublists. The first row $x$ is any measurable
complex row with counting norm bounded by $L\ge0$ where
$\rho\ne0$. The remaining list $l$ consists of fixed chiral rows
of either sign, allowing repetitions, dependence and arbitrary
length. They need no orthogonality or normalization. The set $S$
is arbitrary in the sense of the restricted measure. Usual
indicator or disjoint flag interpretations use measurable sets.
There is no renormalization on $S$.

I checked the [physical square](../mass_gap_u02_occupied_20261228/PhysicalSquare.lean)
**6eac3c2b8302f9dfe610d298af5ac7fdb54423b7** against
[Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
**d9abbdc1ba3f43b8fa719d4d302433128f12b480**, the
[coordinate line](../mass_gap_u02_occupied_20261228/CoordinateLine.lean)
**354e0385bbab9e9bb80e3e748386e013a8533b5d**,
[paired weights](../mass_gap_u02_occupied_20261228/PairedWeight.lean)
**b6bcdd9d8348653b98657ce092d0f632bd51e3b1** and
[weighted family](../mass_gap_u02_occupied_20261228/SameLaw.lean)
**ec7e395d26a9a8b3b6f354cec5036d9f5983f525**.
The choice using the first row of each line contributes one
nonnegative summand to the physical square. Applying this to
each $e_i::l$ controls the squared norm of the complete response.
The marked row is handled by spectral Bessel before this step.
Assigning $e_i$ to the left or right explains both traces.
Summing on $i$ before taking roots avoids an extra coordinate
count. The independent square-root bounds on assignments may
lose constants. They retain the actual trace sums.

The pointwise squared inequality has $h^2$ on both sides.
Taking roots restores one factor of $h$. For each assignment
the two factors under the root use identical links. Their
geometric mean is integrable by domination by their sum.
Integrating the nonnegative quadratic in the two square roots
then gives the product of first moments under a square root,
including when either moment vanishes. This is an inequality,
with no probabilistic independence assumption. The empty $M$
on the whole space is one. The argument never divides by the
pointwise $p_0$. The majorant called Budget can be used without
measurability of the dominated function. Its integral conclusion
requires measurability and nonnegativity, both provided here.

## Spectral selection

The selector uses an idempotent annihilating the shifted Gram
on both sides and a commuting inverse witness on the complement.
These polynomial conditions are closed before projection.
A closed subset of the finite-dimensional product is
$\sigma$-compact. Its continuous projection into the Hausdorff
entry space is a countable union of compact sets and is Borel.
This remains valid with the idempotent constrained to any closed
set. Uniqueness identifies the preimage for the chosen projector,
with the separate default zero on the nonexistence set. No bound
on the inverse witness as the rank changes is needed.

The [continuous extension](../mass_gap_u02_occupied_20261228/LocalKernels.lean)
**39f84011febd0c52655f0fbe426bd4fdbf4e7120** agrees with $D$
when $\rho\ne0$. Elsewhere the spectrum used in these sums is
empty and the weighted readings vanish. A nonzero projector on
the active set is equivalent to a zero determinant. Positivity of
the squared Gram and the centered row energy confine every such
root to $[0,1]$. For $a>0$, the selected value below the
moving boundary $b$ is at least $a$ exactly when there is a root
$s$ with $a\le s\le b$ and $(b-s)v=1$ for a real witness $v$.
This preserves the strict upper endpoint. For $a\le0$ the
superlevel test includes the stopping value zero.

Starting below two, each successful step removes one distinct
positive root. The partial sums are measurable and pointwise
eventually exact. The zero determinant event at the origin adds
the kernel once. This proves measurable sums for marks measurable
along every measurable height choice. It supplies neither a
measurable eigenbasis nor continuity through collisions.
The [fixed readings](../mass_gap_u02_occupied_20261228/PolynomialReading.lean)
**782949e203221ac28f1a959d1079968ed48c5cde** give continuous
weighted coordinate coefficients. Expanding just the projected
first row against these suffices for BorelWords, including the
centered family used here.

## Replay

I extracted the pinned sources with git show into a fresh
scratch directory. I matched the 250 previous U01 and U02
sources against the earlier review build, and all sixteen
previous spectral sources against the first review build.
Only their compiled imports were reused. The package revisions
matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in WordPairSquare PairRadicals PairTrace OriginalEnvelope \
           IntegralRadical PairIntegration PositiveBudget ProjectedClosed \
           MeasurableProjection SupportedHeight OriginalBorel ActiveSpectrum \
           FiniteSweep BorelHeights BorelSweep BorelTotal BorelWords \
           CenteredVariation
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eighteen compilations passed. All 93 distinct theorem names
matched axiom reports listing only propext, Classical.choice
and Quot.sound. The reports agree with the author's logs.

**Independent finite checks.** I ran an in-memory script with
`OPENBLAS_NUM_THREADS=1 python3 -I -B -W error -`, SymPy Gaussian
rationals and seed 281812. I formed 49 paired states on eight
coordinates, allowing zero, equal and unit heights. I used actual
exterior creation and removal for the toy states, varying complex
first rows, fixed chiral lists of lengths through nine, and a
finite weighted measure with 21 restrictions including empty,
vanishing-density and singular cases. I checked 1,049 moving
boundary tests, 279 descents, 2,352 square identities and 539
response and variation cases. In 47 cases a singular configuration
contributed nonzero variation, including 42 with a nonzero
origin term.

All 231 restricted bounds and 32,886 individual assignment
bounds passed. Direct interval comparison alone was inconclusive
on exact equalities. I used rational enclosures of width at most
$10^{-40}$ for each radical and checked 576 remaining equalities
by verifying exact rational proportionality of the radicals.
These examples check the arithmetic and ordering. The Borel and
Haar claims rely on the proofs.

**Limits.** The integrated estimate concerns the centered
coefficient with a single projected first row. Its absolute
sum includes the origin, even when the vacuum vanishes.
A measurable mark on a fixed weighted reading has a broader
measurability result. The trace estimate itself is for the
fixed chiral spectators above. No uniform control of the trace
moments over the regulators, simultaneous history-dependent
spectator family, general multi-line cut, vanishing spectral
tail or mass gap is established. The next requirement is to
bound the paired integrals and their traces on the physical
families with the common normalization. This is supporting
evidence only for U1.U08. No grading or external refereeing.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
