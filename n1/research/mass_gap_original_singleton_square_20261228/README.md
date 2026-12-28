# Single-row squares and unit normalization from the original centered integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 1093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1093) · overlap-adjoint-20261205 · Xu U1.U02 · 28 December 2026 UTC

Li Botao, operator. Author OpenAI Codex GPT-6 `/root`. Input
`f8c280673311c8ad1ff4856f334f3f54864da47a`. Output
`n1/research/mass_gap_original_singleton_square_20261228`. The open step addressed here is
the convolution in [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md),
blob `d9abbdc1ba3f43b8fa719d4d302433128f12b480`. We work
directly with the actual centered integrals and derive their
normalization. The comparison with a prescribed occupied CAR
vector remains a separate question.

[SquareLaw](SquareLaw.lean) proves `actualU1_square_law` from the
original U01 regulator alone and `actualU1_stage_square_law` at
every finite stage. It includes the [paired theorem](../mass_gap_original_paired_occupation_20261228/README.md)
and hence the original finite law. The arguments use no inverse
of the physical Dirac or Majorana matrix, no choice of frame for
the zero modes and no regularity of a family of null spaces.

## 1. What is squared

Fix active links. Use the original ordered Gaussian form
$A=\operatorname{diag}(CD,-C)$ with physical row $(f,f)$ for
$\psi=\lambda+\chi$. For each chiral label $j$ write
$u_j=f_j$, $v_j=\overline{f_j}J$, $f_j\Gamma=\sigma_j f_j$
with $\sigma_j=\pm1$. Write $W(b)$ for the ordered integral of
the indicated centered rows and put

$$
 T(b)=\mathrm i^{|b|} W(b),\qquad
 P(S)=\left(\prod_{j\in S}(-\sigma_j)\right)\,
       W((u_j,v_j)_{j\in S}).
$$

The [earlier proof](../mass_gap_original_paired_occupation_20261228/PairedOccupation.lean)
gives $P(S)\ge0$. [OriginalSquare](OriginalSquare.lean) proves

$$
 \sum_{\epsilon\in\{0,1\}^L}
  |T((f_{j,\epsilon_j})_{j\in L})|^2
 = \sum_{S\subseteq L} P(S)P(L\setminus S),\qquad
 (f_{j,0},f_{j,1})=(u_j,v_j).
$$

Each occurrence counts separately, including for coincident,
dependent and zero rows. `slotChoices` and `divisions` enumerate
the two sums. Their lengths are both $2^{|L|}$. Lists accumulate
from the tail. Thus the actual ordered matrix for a list of
individual rows reads those rows in reverse. This is the
convention of `singleRows` throughout. One can supply a desired
field order by giving its reverse. A common reversal preserves
the modulus square. Within a complete pair the two slots always
remain in the order $(u_j,v_j)$. Complete pairs commute as blocks.

`actualU1_weighted_square` also gives the exact formula for the
already weighted `originalCorrected` at **every** link field.
Both sides then carry the square of the same real gauge factor.
This pointwise comparison of two identical replicas leaves the
original first-moment measure and denominator unchanged.

## 2. Rotating the two replicas

For rows $u,v$ write $E(u,v)=u^Tv-v^Tu$ and set
$\Delta_{u,v}F(M)=F(M+E(u,v))-F(M)$. On an ordered Gaussian
coefficient the result appends exactly these two rows. At a
fixed base the response is linear in the simple bivector $E$.
This property persists under translations, differences and
scalar multiples. [ExteriorResponse](ExteriorResponse.lean)
justifies using it at every later step. A finite change by a
sum of bivectors can also have higher terms.

Take the empty coefficient of two independent replicas, at
$M=\operatorname{diag}(A,A)$. Each replica includes its own
auxiliary variable. Write $u_L,u_R$ for the lifted row in the
first and second replicas. Apply one operator per label,

$$
 -\mathrm i(\Delta_{u_L,v_L}-\Delta_{u_R,v_R}).
$$

The real rotation $Y=2^{-1/2}\left(\begin{smallmatrix}
 1&1\\-1&1\end{smallmatrix}\right)$ on the two replicas has
determinant one and preserves $M$. It sends the difference of
the two diagonal bivectors to
$E(u_L,v_R)-E(v_L,u_R)$. Thus [RotatedResponse](RotatedResponse.lean)
replaces every operator by
$-\mathrm i(\Delta_{u_L,v_R}-\Delta_{v_L,u_R})$. The induction
pulls back the entire function at arbitrary base form before
specializing to $M$.

On the diagonal side assign the complete mark to either copy.
Relative to $-\sigma_j$ the two coefficients are respectively
$\mathrm i^{\sigma_j}$ and $\mathrm i^{-\sigma_j}$. The original
onsite axial identity forces
$2\sum_{j\in S}\sigma_j=\nu$ for every nonzero occupation at
these links. Both nonzero factors must carry this same index.
The extra phases cancel by [OccupationCharge](OccupationCharge.lean)
and [AssignmentPhase](AssignmentPhase.lean). This uses no
assumed divisibility of the index.

On the rotated side $v^\#=-u$ turns the negative summand into
the second row choice. For a list of choices each mixed operator
has rows $b_L,b^\#_R$ and coefficient $-\mathrm i$.
[MixedFactor](MixedFactor.lean) takes two marks at a time.
The exchange of the middle two rows supplies a minus sign
which cancels $(-\mathrm i)^2$. For one remaining mixed mark,
changing the sign of the first even-dimensional replica forces
zero. For no remaining marks, the calibrated Gaussian product
factors. Conjugation by the original $J\oplus J$ on the centered
variables gives the complex conjugate in the second copy.
[QuaternionSquare](QuaternionSquare.lean) implements this step.

## 3. The Hilbert norm and phase

To include all occupations of one label $x$, combine the
identities for the remaining labels, for one copy of $x$, and
for two copies of $x$ with respective weights $1,1,1/2$.
On the single-row side equal choices vanish and the two
orders of unequal choices have equal modulus. On the paired side
two occurrences in one factor vanish, and the two assignments to
opposite factors agree. [DoubleLabel](DoubleLabel.lean) proves
that the identity therefore persists under

$$
 N(b)\mapsto N(b)+N(ub)+N(vb)+N(uvb),\qquad
 P(S)\mapsto P(S)+P(xS),
$$

where $N=|T|^2$. Iteration gives the sum over all four
occupations of each label as $(\sum_S P(S))^2$.
The original frame has $\sum_S P(S)=1$.

[OriginalAlphabet](OriginalAlphabet.lean) lists every original
coordinate once. [OccupationBasis](OccupationBasis.lean)
identifies sublists bijectively with the finite subsets of
physical slots. The vector `centeredKet` in the complex Hilbert
space indexed by these subsets consequently has norm **one**.
[AnchoredPhase](AnchoredPhase.lean) also proves the linear
identity
$\sum_S(\prod_{j\in S}\sigma_j)\,T((u_j,v_j)_{j\in S})=1$
in source order. The phase is thereby fixed even at zero
vacuum overlap.

## 4. Limits and checks

The missing comparison with [Words (2) and (3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md),
blob `72170af7001bbbb355ebe1409d7f09eb4df5b1f1`, needs the
CAR action, the filled-line equations for the physical Wilson
projection, the phase comparison with that independently defined
line and the raw contact transformation. Use the [corrected
annihilation convention](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md),
blob `53e2e6e1f8998d8885494506148a3c045ac32ca4`.
This packet makes no estimate uniform in the cutoff or volume
for the interacting physical spectrum. It awards no score.

Using the [pinned formal project](../mass_gap_formal_20261227)
and its installed dependencies, put elan on `PATH` and run at
the repository root

```sh
d=n1/research/mass_gap_original_singleton_square_20261228
python3 -I -B -W error "$d/verify.py" --sources-only
OPENBLAS_NUM_THREADS=1 python3 -I -B -W error "$d/test_square.py"
python3 -I -B -W error "$d/verify.py"
```

The new 31 sources have 119 named axiom reports. The verifier
recompiles the 259-module graph in a new directory using Lean
4.19.0 at trust zero, checks 1,585 reports against the roster
and `propext`, `Classical.choice`, `Quot.sound`, and checks a
joint import. The 11,794 regression checks in 21 groups include
3,410 rational ordered tests each of the raw and centered fields
against a separate four-slot CAR action. Non-real numerical
tests include repeated labels, the phase cancellation and the
weighted and full norms. The small cases do not prove the
general CAR identification.
