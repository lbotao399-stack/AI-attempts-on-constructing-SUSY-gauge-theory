# Review of paired frames and the physical occupied characteristic

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite paired wedges, phase and source identities below.**
I reviewed the nine new modules from
**7fdefa0c16c18f2065f26c801ea1f0f51e14b102** through
**54548f95a42fb5cef0e144ce9f4cdc9513695d70**. The occupied directory
changed from tree **498bea790b2b566c6affe6f6d01731e1b683921b** to
**f50261f45367c674cf13a62dbbeb4d206f4a17c7**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| RowMetric | b1603b0506374847a28f4f4a7907d86f938edf45 | 7 |
| PairFrame | 5a31552d4eb4aa1ac65a0942fe4024cad51c201d | 4 |
| FrameResidual | df1394e9506f2c4cd1987b533008e2803a5b7ce3 | 6 |
| PairExtension | dc7d1153c9fbbc4f2685c1403bbd2ce17bd53137 | 3 |
| PairedSpanning | 5794917746ced414e413e2e1fdb57e50798227f3 | 4 |
| ParticleWord | eccdc8523eb21d5cd094fa91adf91dbb14be0a27 | 6 |
| PairedWedge | 8ac9a23da146b9a3682e6429242e5ba36ca61af0 | 6 |
| PhysicalPhi | 71f6261957b96e6202fc95c7f738b7f82e37fdfb | 6 |
| OccupiedCharacteristic | 3a60bbf89c1655d4ec05e6ec6825342da5b8c2ab | 6 |

**Inputs.** I checked the [U01 regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral package](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** and
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**.
The immediate inputs include [donor uniqueness](DonorPhase.lean)
**9836dc3b982b9d46eb2d6a5251a00fbaa3550d40**,
[the pair move](DonorMove.lean)
**301efdd765457e0b33c67e502d0e716ea37cb4be**,
[the vacuum](ParticleVacuum.lean)
**2ec2852cc9a8df7bb9a1e0f8c6f7450238c9bf7a**,
[ordered operators](FockWords.lean)
**5ecc8fe8171e23bbb7947c94ae717b1981ec8c1a** and
[bare coefficients](BareCharacteristic.lean)
**c7b04ad6ac4a5f5a9b958a5d7dbd364c808b99f6**.

I compared the signs to
[measure §§1–4](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13** and
[occupied words §1](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** with the
[annihilation erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4**.
The physical theorem uses even nonzero side, four antiperiodic
spin seams, the original site–spin–color order and
$\mathrm{gaugeDensity}(\beta,U)\ne0$. It uses U01's positive Majorana
exponent with the massless half-overlap $D$.

**Frame construction.** For an orthogonal quaternionic projector
$P$ the test row $u$ represents the column $u^T$. The range condition
is $uP^T=u$. The row metric $h(u,v)=u\bar v^T$ is linear in the
first argument. Thus the subtraction from $y$ along a unit $u$
really is $h(y,u)u$. Processing the tail first leaves a residual
orthogonal to that tail. Removing its component along the head
preserves that orthogonality and the range condition. The difference
from the starting vector belongs to the old span.

For $J=J_{\rm spin}$ the partner $Ku=\bar uJ$ has column
$-J\bar u^T$. Hermiticity and $PJ=JP^T$ keep it in range.
It has the same norm, is orthogonal to $u$, and $K^2=-1$.
Since $h(Ku,Kv)=\overline{h(u,v)}$, a residual orthogonal to both
members of each old pair has a partner with the same property.
The zero residual branch needs no normalization. Each other branch
normalizes by the positive real norm and inserts the ordered pair.
The enlarged span contains the old span and the current projected
row. Processing every $e_iP^T$ gives the full range by linear
expansion, including the empty range.

**Occupied lines and phase.** With the common physical empty state
$V_0$, the wedge is the ordered creation word for the expanded list
$u_1,Ku_1,\ldots,u_r,Ku_r$. Creation in its span kills that word by
anticommutation and linearity. For a member $v$ of the frame,
$v(f(1-P))^T=0$, so annihilation outside the range passes to $V_0$.
These are exactly the two filling constraints. Orthogonality supplies
the vacancies needed at each creation step for the adjoint isometry.

The top-volume functional $d$ obeys
$d(a^\dagger(u)V)=d(a(uJ)V)$ and $d(V_0)=1$. Moving the first
creator through $d$ contracts it with the adjacent partner with
coefficient $uJ(Ku)^T=1$. Its annihilation on the remaining
word vanishes. Induction gives $d=1$ on every paired wedge.
I checked the match to the donor polynomial analytically. Moving
the first creator across an arbitrary creator list gives the
Pfaffian expansion with terms $(-1)^{j-2}u_1Ju_j^T$ at positions
$j\ge2$. In the paired orthonormal frame these blocks have upper
entry $+1$ and all cross-pair entries vanish. This checks the donor
phase on the filled words. The Lean proof uses the direct pair
recursion.

The earlier uniqueness at fixed $d$ therefore gives frame
independence and equality to the reference and original functionals
for $P_+$ and $\Pi=(1+\operatorname{polarity}(H))/2$, respectively.
Both use the same $V_0$. This fixes the phase even when their
mutual overlap vanishes. No rank matching is required.

**Characteristic.** The square-zero slot action lifts to the exterior
algebra. On a blade it gives the ordered $X$ product. For the physical
reference, matrix elements of this action equal the coefficient chart
on every blade and therefore on the whole algebra. Bijectivity and
the inner product identity follow from the chart. The reference
obeys the corrected $X_i\Omega_+=0$.

For the resulting wedges $\Omega_+,\Psi$, the matrix element
functional $\Phi$ is the centered source. The contact in (2) is
the finite product of $1-\eta_i\eta_j$ over packed pairs with
$e_i C=e_j$. It implements $\exp(\eta^T C^{-1}\eta/2)$ because
$C^{-1}=-C$. The action times multiplies coefficients on the
right and this product is even. The resulting bare functional
has exactly U01's left-source sign $(-1)^{k(k-1)/2}$.

The raw column $O=X+CY=a+Ja^\dagger$ reads $-i$ times right
append on the test, in the written word order. Hence $i^k$
recovers fieldWord as in (3). The same factor with $X$ recovers
jointRead with independent Gaussian $-C$, since that Gaussian
has vacuum one and its graded joint reading cancels the contact.
These identities include arbitrary complex rows at fixed links,
the empty word, repetitions, odd words and degrees above the slot
count. There is no division by the physical vacuum Pfaffian.

**Replay.** I matched 19 U01, 96 finite-measure and 89 earlier
occupied sources to both commits and the previous clean build,
then reused their compiled imports. I extracted the nine new sources
from Git into a fresh overlay first on LEAN_PATH. Package revisions
matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in RowMetric PairFrame FrameResidual PairExtension PairedSpanning \
           ParticleWord PairedWedge PhysicalPhi OccupiedCharacteristic
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All nine compilations passed. I matched 48 distinct theorem names
to axiom reports confined to propext, Classical.choice and Quot.sound.

**Independent checks.** In Gaussian rational arithmetic I compared
ordinary occupation wedges and exterior source multiplication on
12,544 coordinates in 49 eight-slot models, including 33 with zero
vacuum. I tested the ordered $J$ donor, rotations of the paired
frames and both directions of contact conversion. There were
400 nonzero centered coefficients. In a separate numerical check
I built 176 frames using eight orders of projected slots on 22
projectors of ranks zero through eight in steps of two. The largest
wedge or donor discrepancy was below $10^{-15}$.

On side two, I compared ordered particle matrix elements from
occupied minors against augmented Pfaffians for the raw, centered
and joint Gaussian coefficients. The 46 word choices included
complex combinations, repeats and a field with numerical nullity
eight. Nineteen readings changed under centering. The maximum
absolute discrepancy was below $2\cdot10^{-16}$. I also reversed
and rotated the quaternionic pairs and checked the occupied minors
and donor Pfaffians.

**Limits.** These are exact pointwise finite identities. Frame
existence and independence require no measurable frame choice.
This review does not certify an imported external implementation
of the donor polynomial, an integrated comparison, a uniform
limit or a supplier decision.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
