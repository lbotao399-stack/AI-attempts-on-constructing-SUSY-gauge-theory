# Review of the centered square and diagonal convolutions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite equality and diagonal nonnegativity below.**
I reviewed the eleven new modules from
**bce4086bf6c520ff2cc2a9871210216b2640bb33** through
**0d1749c2eaf57016a8b57954b411e27b04cc799c**. The occupied directory
changed from tree **74e468213d86470839417bae232fcafec62e82e6** to
**96b29aa1487b51888442a647279bd59ac196fbea**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| OrderedConjugation | c618e0dc2c4a0484658ad09044074e621b7a6f14 | 5 |
| PartnerOrientation | a6b0ea254c08beaceef86e291a564e96de6e22c4 | 5 |
| PartnerBra | 253baed508c0ba39dc0cddda3917cec69600fc93 | 6 |
| PartnerRead | b79e5324ecb42441cf6161ff0c0f43b1c801aef4 | 4 |
| PairRows | 43c2ed42bb339e658eb4f114ba43b3bbc8339caf | 5 |
| VacuumParity | 02c31ea5cfdf460f1ec969ced73bdd0438cf85a0 | 5 |
| SplitSquares | 81b57bf421d5da1028b380d84181231818cc9146 | 4 |
| WholePairs | b980531ed2c7c647603de3cba15bb05cbd682e25 | 10 |
| PairAssignments | 12e3799e493dfe3b82e946667f9e02b92ed9c180 | 7 |
| DiagonalPairs | fa667f2e9add7222ebc3531dce7e6360c6a9c0e5 | 5 |
| CenteredSquare | e78def3d6915b4737a74ab380330e5f4bc0666e1 | 4 |

**Inputs.** I checked [U01](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral input](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25**,
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**,
particularly PhysicalCongruence, ChargeOrientation and OrderedReality,
and the [exterior](exterior_review.md) and [rotation](rotation_review.md)
inputs. The comparison uses [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
**d9abbdc1ba3f43b8fa719d4d302433128f12b480** and
[occupied words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** with the
[dagger erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4**.
The finite theorem uses the original U01 spin seams in all four axes.

**Conjugation.** Take even nonzero side $n$ and fixed links with
$\rho_\beta(U)\ne0$. Let $J$ be the lifted spin matrix,
$Kf=\bar fJ$ and $M=CD_m$. The fixed-matrix condition gives
$J^T\bar M J=M$. The determinant of $J$ is one by congruence on
the real unit-mass charge with oriented Pfaffian one. Thus applying
source congruence to $\bar M,\bar f$ gives
$W_m(Kf_1,\ldots,Kf_k)=\overline{W_m(f_1,\ldots,f_k)}$
for every real $m$, including a singular $M$. Conjugation preserves
order and the permutation signs. There is no cancellation of a
possibly zero massless vacuum.

For $W=W_0$, the inductive relation Mates includes the empty
bra, addition, conjugated scalar multiples and simultaneous appends.
The contraction proof uses $(Kz)\cdot(Ku)=\overline{z\cdot u}$.
Since $K(uC)=(Ku)C$, it carries $x(u)$ to $x(Ku)$ for the
centered action $x(u)=R(u)+L(uC)$. Applying it to $Ku$ produces
$-x(u)$ on the other bra. The evaluation induction moves each
append to the **front** of the remaining spectator row list.
This preserves the same order in both words. The relation suffices
for every generated expression used in the proof.

**Singleton sum.** For first bra parity $t=(-1)^d$ the split
operator evaluates on a bilinear functional $Y$ as

$$
 t\big[Y(x(f)a,x(Kf)b)-Y(x(Kf)a,x(f)b)\big].
$$

The minus in the second term is exactly the one needed to use
$K^2=-1$. The parity flips at every slot. With $\phi_0=1$ and
$\phi_1=-i$, $i(-1)^d\phi_{1-d}=\phi_d$. At the empty tail the
value on an odd first bra is zero, while an even first bra gives
$W(a)\overline{W(a)}$. Thus the rotation phase $i^\ell$ converts
the full split moment at the two empty bras to the sum of squared
absolute values, one independent choice of $f$ or $Kf$ per label.
Each term has coefficient $+1$, including choices of $Kf$.

**Whole pairs and repeats.** A line has definite chirality $s$.
Its pair acts by $(-s)x(Kf)x(f)$, inserting $f$ first. This is the
source sign $s$ times the two-field phase $-1$. Complete pairs
commute and square to zero. Hence the reverse nesting in pairedBra
has the value in original pair order. Under Mates the minus from
$K^2$ cancels the transposition within the pair. The full value
is real, so taking its real part loses no information.

Writing $P(A)$ for this real pairedValue, the assignment recursion
sums over occurrences. With inherited order in each sublist, the
convolution is

$$
 \mathcal C(L;a,b)=\sum_{S\subseteq {\rm positions}(L)}
 P(L_S\mathbin{\Vert}a)\,P(L_{S^c}\mathbin{\Vert}b).
$$

Here $\Vert$ denotes concatenation. Expansion of the paired
moment proves the centered singleton sum equals $\mathcal C(L;[],[])$.
If two equal labels are prefixed to $L$, assignments putting both
in one copy vanish. The two surviving assignments give twice
$\mathcal C(L;x::a,x::a)$ when both initial tails are $a$. Iteration gives
$\mathcal C(L;a,a)\ge0$ for every $L,a$. This retains multiplicities
including repeated lines at singular fields. Both copies always
use the same links and undivided functional.

**Replay.** I compared the sources of the 19 U01, 96 finite-measure
and 21 earlier occupied modules with both commits before reusing
their reviewed compiled files. I extracted only the eleven new
sources from Git for compilation in a fresh directory. LEAN_PATH
began there and continued with the same package paths as the author.
Package revisions matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in OrderedConjugation PartnerOrientation PartnerBra PartnerRead \
           PairRows VacuumParity SplitSquares WholePairs PairAssignments \
           DiagonalPairs CenteredSquare
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eleven compilations passed. I matched 60 distinct theorem names
with axiom reports confined to propext, Classical.choice and Quot.sound.

**Independent checks.** Direct exterior matrices on seven four-slot
models gave 560 checks of raw conjugation over five masses, 518
square identities, 2,072 spectator phase checks, 3,108 diagonal
convolutions and 6,216 duplicate identities. They included 20
nonzero singleton sums with zero vacuum and 148 nonzero odd-prefix
phase tests. Separate side-two numerical checks used all 192 slots,
four spin seams, flat, weakly perturbed and commuting holonomy
links including nullity eight. I used augmented Pfaffians on 39
lists with 1,809 singleton choices, including complex nonorthogonal
tests and repeats. Maximum absolute residuals were below $10^{-16}$
for partner conjugation and $10^{-18}$ for the squared sums.

**Limits.** This proves the equality and diagonal convolution
inequality for the defined centered action. Positivity of each
$P(A)$, the auxiliary-field normalization and identification
with the occupied ket require separate arguments. There is no
Haar-integrated bound, uniform estimate or full supplier decision.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
