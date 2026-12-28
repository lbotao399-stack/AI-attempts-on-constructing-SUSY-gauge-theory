# Positive paired occupation from the undivided original source

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 1093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1093) · overlap-adjoint-20261205 · Xu U1.U02 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 `/root`, author. Input
`624b90fab3e07733fdcff7ea80fe329aaee67380`. Output
`n1/research/mass_gap_original_paired_occupation_20261228`. The first missing result addressed here was
positivity of the paired coefficients in [Square §1, (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md),
blob `d9abbdc1ba3f43b8fa719d4d302433128f12b480`, on the literal
original centered word at every rank.

[PairedOccupation](PairedOccupation.lean) proves
`actualU1_paired_law` from an actual U01 regulator alone, and
`actualU1_stage_paired_law` at each member of an arbitrary such
sequence. The proof includes the [finite Euler law](../mass_gap_original_link_euler_20261228/README.md).
For each fixed active gauge field it gives a nonnegative function
of chiral **pairs** with unit sum on the complete physical frame.
It uses the actual two-field integral for $\psi=\lambda+\chi$.
Here $\chi$ is the onsite auxiliary variable. Both variables live
over the same gauge configuration.

## 1. A sign on the whole cone

Write $J$ for the literal spin matrix `spinJ` in the U01 slot
order, $\Gamma$ for chirality, $C=-J\Gamma$, and $D$ for the
massless overlap. At fixed active links use the quadratic form

$$
 M(D,Z)=
 \begin{pmatrix}
 CD+CZ & CZ\\
 CZ & -C+CZ
 \end{pmatrix},\qquad
 p_D(Z)=\operatorname{Pf} M(D,Z).
$$

The two copies are in original order with the physical one first.
The sign is fixed at $p_1(0)=1$ by the two original calibrated
words for $C$ and $-C$. We allow any $Z$ satisfying

$$
 ZJ=J\overline Z,\quad (CZ)^T=-CZ,\quad
 \operatorname{Re}(v^\dagger Z v)\ge0\quad\text{for all }v.
$$

[PairDeterminant](PairDeterminant.lean) and
[PencilContinuation](PencilContinuation.lean) give

$$
 p_D(Z)^2=\det(D+Z(1-D)),\qquad p_D(Z)\ge0 .
$$

For the determinant multiply on the right by the block lower
unitriangular matrix with entry $-D$ below the diagonal, then on
the left by the one with entry $-1$. This gives the diagonal blocks
$C(D+Z(1-D)),-C$ and zero below the diagonal. The constant factor
is fixed by $p_1(0)^2$.

The determinant identity alone leaves the sign undetermined.
Conjugation of the ordered integral is a change of variables by
$J\oplus J$, an orthogonal matrix of determinant one. This proves
reality for the whole interpolation. In a null vector $(x,y)$ of
$M$ one has $y=-Dx$ and $Dx+Z(1-D)x=0$. Therefore the pencil is
invertible on the first two edges

$$
 (1,0)\longrightarrow(1,1)\longrightarrow(D,1).
$$

Along the second edge only the linear symmetry relations on $D$
are used. Now fix the true $D$. The overlap identity gives

$$
 (1-D)^\dagger D+D^\dagger(1-D)=0.
$$

On the last edge $Z_t=(1-t)1+tZ$, $0\le t<1$, take the real
inner product of the null equation with $(1-D)x$. Strict
positivity forces $(1-D)x=0$ and then $x=0$. Thus the sign
persists through all $t<1$. Continuity gives the weak inequality
at $t=1$, including when the Pfaffian vanishes. There is no
choice of eigenbasis on a zero-mode stratum.

## 2. Arbitrary chiral pairs

For each label let $f\Gamma=\sigma f$, $\sigma=\pm1$,
$f^\#=\bar fJ$, and $G_f=f^\dagger f+(f^\#)^\dagger f^\#$.
Then $f^{\#\#}=-f$ and the partner has the same chirality.
[PairIncrement](PairIncrement.lean) gives the sign

$$
 CG_f=-\sigma(f^T f^\#-(f^\#)^T f).
$$

For arbitrary rows $B$, write $W_Z(B)$ for the same ordered
integral against $M(D,Z)$ with rows $(B,B)$. Rank-two insertion
in [PairPerturbation](../mass_gap_original_link_euler_20261228/PairPerturbation.lean)
then gives, exactly,

$$
 W_{Z+tG_f}(B)=W_Z(B)+t(-\sigma)W_Z(B,f,f^\#).
$$

All four quadratic blocks change. Each $G_f$ belongs to the cone.
Inductively retain an arbitrary background $Z$ there. Nonnegativity
for all real $t\ge0$ forces the slope to be real nonnegative.
This proves

$$
 P(A)=\left(\prod_{j\in A}(-\sigma_j)\right)
 W_0((f_j,f_j^\#)_{j\in A})\ge0.
$$

The minus per pair comes from $\mathrm i^2$ in passing from
source to field order. The code accumulates complete pairs from
the tail of the list. Interchanging two complete pairs uses four
odd exchanges, so the block order makes no sign difference.
No independence, separation or orthogonality of the rows is
needed. [OriginalPairSign](OriginalPairSign.lean) proves the
corresponding nonnegative normalized Haar reading for gauge-dependent
rows whose restriction to the original active locus admits a
continuous extension to the full gauge space (`onOriginal`), with
a fixed sign product. The zero-weight locus contributes zero. Active fields
with vanishing vacuum still occur in that integral.

## 3. Normalization

[PairExpansion](PairExpansion.lean) expands
$p_D(\sum G_f)$ as the sum of $P(A)$ over all sublists, counting
choices of repeated labels separately. For the actual physical
frame use each site, colour and chirality once. The first coordinate
of the spin pair has partner the second, in the original U01
order. [CompleteLines](CompleteLines.lean) proves $\sum G_f=1$.
The determinant at $Z=1$ is one and the sign is positive. Thus
the sum of all assignments is one. In the gauge-weighted convention
the same sum is the **gauge density**, including on inactive links.
It need not equal the vacuum density. The assignment distribution
is at fixed links and never replaces the common vacuum denominator.

## 4. Scope and verification

The convolution with choices of single rows in the second part
of Square (1), and the identification of these coefficients with
the normalized filled CAR state of [Words (2)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
with its [annihilation erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md),
require further arguments. In particular the assignment sum in
§3 by itself gives no Hilbert norm for all the single-row
coefficients. No uniform continuum estimate, score change or
mass-gap conclusion follows from this finite packet.

Use the [formal project](../mass_gap_formal_20261227) toolchain
and pinned packages with elan on `PATH`. The extra list import
is `Mathlib.Data.List.Sublists`. At the repository root run

```sh
d=n1/research/mass_gap_original_paired_occupation_20261228
python3 -I -B -W error "$d/verify.py" --sources-only
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error "$d/test_occupation.py"
python3 -I -B -W error "$d/verify.py"
```

The verifier adds 26 modules and 104 named reports to the
202-module parent. It recompiles all 228 in an empty temporary
directory with Lean 4.19.0 at trust zero, checks 1,466 reports
allowing only `propext`, `Classical.choice` and `Quot.sound`, and
checks their joint import. The 2,092 regressions in 34 groups
include small rational exterior products, zero and saturated
sectors, failed signs outside the hypotheses, and a separate
numerical 192-slot free AP calculation with complex rows.
