# Review of filled-line uniqueness, donor normalization and the particle vacuum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite claims specified below.** I reviewed the
ten new Lean modules from **9f23274e1a29b5eb64f16b38980fdd4e8e4d3997**
through **7fdefa0c16c18f2065f26c801ea1f0f51e14b102**.
The occupied directory changed from tree
**c05973b62af9aed53c368667af4948b888ed5bc9** to
**498bea790b2b566c6affe6f6d01731e1b683921b**.

I also reviewed the first version **d01493660e7dc4e241cf54d71c51bea78ad2f392**,
tree **43495793247542df791c279f16eaf3105ae3da6c**.
Its SpinPairs blob **80da64545a499c9e45d5c698385d4456a5cb5593**
omitted the axiom report for row_scalar. I checked that theorem by
an independent import. The only subsequent change adds that print.
The table pins the corrected revision.

| Lean module | Git blob | Theorems |
|---|---|---:|
| BladeBound | 4ca6e71cbb1a9cb46b288de5895e65cad7c5b558 | 4 |
| FilledColumns | bfae76b8a066b995345b3b01afbaab9fbf7f03c2 | 4 |
| VolumeDescent | 7078d89961da1e3309b65835eccc9dcdcbaa2ace | 3 |
| DonorPhase | 9836dc3b982b9d46eb2d6a5251a00fbaa3550d40 | 9 |
| ParticleMoves | 3fc316a5ba4096a5b969a2e1aa2228b767e1f08f | 10 |
| DonorMove | 301efdd765457e0b33c67e502d0e716ea37cb4be | 7 |
| SpinPairs | d85e268866d3264eade8a86858e2c8ba2f83d192 | 7 |
| VacatePair | 85fa1db62b8c993656973f030d96d4482e59cbc0 | 7 |
| EmptyReference | c2029be898b5cf84f67ba6ec62025e37bc65e99d | 3 |
| ParticleVacuum | 2ec2852cc9a8df7bb9a1e0f8c6f7450238c9bf7a | 4 |

**Inputs.** I checked the [U01 regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral package](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**.
I inspected [packed orientation](PackedRows.lean)
**a12b6b8701f970cbf8aa419e0631c74143c80d32**,
[partners](ChiralPartners.lean)
**dfa113d92f933272c73ef77bdb9c071c1df21430** and
[the filling conditions](FilledLine.lean)
**c7cdd8cf9a2e57d9a932f7ffa671b710df8686e0** against
the earlier [norm](norm_review.md) and [column](filled_review.md)
reviews. I compared the ordering to
[occupied words §1](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** with the
[annihilation erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4**.

**Contraction and uniqueness.** Write $N=P_-$, $J=J_{\rm spin}$,
$O(f)=a(f)+a^\dagger(fJ)$. For a quaternionic orthogonal projector
$P$ one has $P^T J=JP$ and $PJ=JP^T$. On a solution $V$ of
the two filling constraints, the latter identity kills the creation
part of $O(fP)V$. This gives

$$
 a(f)V=O(fP)V,\qquad
 a^\dagger(f)V=O(fJP)V-O(fJ)V.
$$

Resolving the second source column then gives
$Y(z)V=O(zJ(P-N))V$. The factors $i$ for right contraction $L$
and $-i$ for right append $R$ imply
$V(L_z b)=-V(R_{zJ(P-N)} b)$. For the actual Wilson projection,
$J(P-N)=-CD$, so this restores the original undivided Majorana
equation.

Define $d(V)$ by evaluating the packed top blade of degree $m=12n^4$.
On nonzero side this reindexed coordinate list is a basis. Thus
$d(V)=0$ forces every degree $m$ reading to vanish. Alternation kills
degrees above $m$. At any $k<m$ take an injective coordinate word $b$
and a missing slot $i$. Then $L_i R_i b=b$. The contraction equation
at $R_i b$ expresses $V(b)$ by a degree $k+2$ reading, including
degree $m+1$ when $k=m-1$. Alternating extension and descent therefore
give vanishing on all blades and hence all bras, with both parities
covered.

For two solutions at the same $P$, their difference again satisfies
the filling constraints and therefore the contraction equation.
Equal $d$ gives equal vectors. With one solution $W$ satisfying
$d(W)=1$, every solution is $d(V)W$. No invertibility or nonzero
vacuum reading is needed. On even nonzero side the packed orientation
gives $d=1$ for the reference and the original functional. The latter
is a unit solution for the Wilson projector on
$\mathrm{gaugeDensity}(\beta,U)\ne0$, including singular $D$.
The regulator keeps all four spin seams antiperiodic.

**Pair sign and physical vacuum.** Appending to the top blade gives
$d(O(f)V)=0$, so $d(a^\dagger(u)V)=d(a(uJ)V)$.
For the unit row $u$, the partner $v=\bar u J$ has column
$-J\bar u^T$. It is orthogonal to $u$ in the Hermitian metric and
$\bar v=uJ$. Moving the first creator in
$a^\dagger(u)a^\dagger(v)V$ through $d$ therefore gives the
positive CAR coefficient $v\bar v^T=1$ when $a(\bar v)V=0$.
Norm preservation additionally uses $a(\bar u)V=0$. The removal
lemma uses the bilinear condition $uu^T=1$. Its application here is
to a real coordinate.

The reference fills spins 0 and 1 and leaves 2 and 3 vacant.
At fixed site and color $e_0J=e_1$, and the pair is removed by
$a(e_1)a(e_0)$, with spin 0 removed first. The CAR keep spin 1
full after that first step. The adjoint isometry applies at both
steps and $d$ stays one. Anticommutation preserves prior vacancies
and the other full pairs. Finite set induction removes every plus
pair once. Linear expansion then gives annihilation by every complex
row. The resulting unit vector with $d=1$ satisfies the zero
projector constraints, hence is unique.

**Replay.** I compared 19 U01, 96 finite-measure and 79 earlier
occupied sources to all three commits and the previous clean build,
then reused those compiled imports. I extracted the ten new sources
from Git into a fresh overlay first on LEAN_PATH for each version.
Package revisions matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in BladeBound FilledColumns VolumeDescent DonorPhase ParticleMoves \
           DonorMove SpinPairs VacatePair EmptyReference ParticleVacuum
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All ten compiled at both revisions. The first build printed 57
reports. I audited the missing entry using the following file.

~~~~sh
printf 'import XuGap.SpinPairs\n#print axioms XuGap.OriginalMeasure.Occupied.row_scalar\n' > RowScalar.lean
lean --trust=0 -j1 RowScalar.lean > log/RowScalar
~~~~

The clean rebuild of the corrected revision printed all 58 reports.
I matched them to distinct theorem names. The only axioms were
propext, Classical.choice and Quot.sound.

**Independent checks.** In Gaussian rational arithmetic I reconstructed
all 12,544 coordinates from volume one in 49 eight-slot models,
33 with zero vacuum. All 50,176 choices of missing slot agreed
with direct exterior multiplication, including 392 checks at degree
seven.

In an independent numerical occupation basis with 256 masks, the
filling constraints had one-dimensional kernels in 22 projection
examples of ranks zero through eight in steps of two. Adding the
volume reading removed the kernel in every example. The empty raw
reading failed to do so in 17. I checked donor preservation and
norm for 32 complex unit pairs on states vacant in those modes.
Reversing the two creators negated the reading. A separate signed
occupation calculation in U01 side-two slot order checked 6,336
removal and reinsertion steps over 66 orders of the 48 plus pairs.

For a numerical check on side two, three choices of missing-slot
order reproduced 39 direct augmented Pfaffian readings through
twelve slots below the volume. The largest absolute error was below
$10^{-15}$. Flat, weakly perturbed and commuting holonomy links
included numerical nullity eight. In that case I also checked
the contraction equation on a nonzero degree-eight reading with
zero vacuum.

**Limits.** This establishes uniqueness at fixed volume reading,
the calibrated physical empty state and the stated pair rules.
A general paired orthonormal frame construction and the identification
of its filled wedge with the calibrated state remain separate claims.
No integrated estimate, uniform limit or supplier decision follows.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
