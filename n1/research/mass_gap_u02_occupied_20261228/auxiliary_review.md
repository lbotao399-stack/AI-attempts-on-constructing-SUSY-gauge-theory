# Review of independent auxiliary fields and the two exterior contact products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite results below.** I reviewed the sixteen
new modules from **2e4003aa20ebbb0c2383d95aed01824301ff18ac** through
**b04449447bb45b946d276ce2448e801a7267a231**. The occupied directory
changed from tree **d9e641481eeb0a31290730e0c70093e1fc7053d2** to
**31fdb600aed9fb4d4c26172b0b46f0d44f12cb5f**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| ExteriorGaussian | 7d2c71a44f92988823ac7727030cfebabd1291d2 | 4 |
| JointInjection | a67dc9c0c3f4b8a1cbe810d2f097c51ad8b2bc8a | 6 |
| ChargeGaussian | e624e0413194c6ce6c0224f27afb2bd2b09188e8 | 4 |
| AuxiliaryShift | ea87d8f2d92a3e35992207a834300a686306d49c | 5 |
| AuxiliaryWords | 22af5fbd503a02973d0712c5348bdaa9475c34d6 | 7 |
| ContactFactor | 3d71434333897ca2e8adbeaff8b9fbc9495ea748 | 5 |
| ContactShear | 02eb7ebae342b23029270905670a6e44769b5609 | 4 |
| PackedContractions | 9d48bcde065b9f4e2ddcd65e26938cb653d19eda | 4 |
| SingleShear | 91af004d06fdd25e02b8483960acd8b2ebc82a76 | 3 |
| ContactProduct | de2c974c3984248de2dc174241b9c2a1726aa1d0 | 4 |
| ContactTransport | cb7d34f94a0ad14ce312b76112cb2de6e562bc78 | 4 |
| SourcePhase | 3a7e6dc13f4400b15fcd142d218db59d10063a81 | 5 |
| TwistedWord | db639195489732e0278eee2eb8ad925273e64959 | 5 |
| BareCharacteristic | c7b04ad6ac4a5f5a9b958a5d7dbd364c808b99f6 | 6 |
| UnitSource | 360ef456cb755e45e31e6c2dfaf766d2126e21f5 | 4 |
| AuxiliaryProducts | 9e3160ad46f9b1bb5f92a0336694e4ad6cfc3479 | 4 |

**Inputs.** I checked [U01](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**, the
[admitted spectral inputs](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25**,
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7** and the
[exterior action](exterior_review.md) and [packed frame](positive_review.md).
I compared the algebra to [measure §§1–4](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13** and
[occupied words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** with the
[dagger erratum](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
**53e2e6e1f8998d8885494506148a3c045ac32ca4**.
The application retains U01's original half-overlap, positive Majorana
exponent, site–spin–color order and four antiperiodic spin seams.

**Auxiliary fields.** Let $R(f)$ append the row on the right,
$L(z)$ contract from the right, and $x_M(f)=R(f)+L(fM)$.
The auxiliary Gaussian $G_A$ reads the same orderedWord
polynomial, with $G_A(1)=\operatorname{Pf}A$. For skew $A$,
the undivided contact gives $G_A R(zA)=G_A L(z)$ on every bra,
including the empty blade via odd degree.

On even nonzero side $n$ the actual $\operatorname{Pf} C=1$.
The congruence by $i\,1$ has determinant $i^{12n^4}=1$ and sends
$C$ to $-C$ by transpose, so $\operatorname{Pf}(-C)=1$ as well.
Since $C^2=-1$, $G_{-C}$ replaces the final appended $f$ by
contraction with $fC$, while $G_C$ uses $-fC$.

In jointRead the second field acts with parity on the first bra.
This implements the graded product for a common ordered list of
tests and a product of two linear functionals. For an auxiliary
$V$ of vacuum one with $V R(f)=V L(fK)$, the last joint slot
equals the shifted first action $x_{M+K}(f)$ plus the difference
of second and first contractions at $fK$. That difference
anticommutes with every preceding joint slot because both
anticommutators are the same scalar. Its empty reading is zero.
Induction from the last slot thus proves the whole shift for
arbitrary first functional $W$. Starting with $M=0$ and $G_{-C}$
gives $x_C$. Starting with $M=C$ and $G_C$ restores the raw word.
This proof does not divide by $W(1)$.

**Exterior products and their action.** Each packed pair $(u,v)$
obeys $uC=v$, $vC=-u$. The direct factor is $1-\eta_u\eta_v$.
Its inverse is $1+\eta_u\eta_v$ by the square-zero property.
Reverse order in the inverse product gives cancellation in both
orders. In ordinary exponential notation the direct product $P$
is $\exp(\eta^T C^{-1}\eta/2)$ since $C^{-1}=-C$. The inverse
$Q$ is $\exp(\eta^T C\eta/2)$. The Lean products are finite.

On a test blade, sourceAction sends $\eta_u\eta_v$ to
$L(u)L(v)$ with $L(v)$ acting first. I checked that this is
ordinary exterior multiplication on the coefficients. Removing
positions $r<s$ in a length $k$ word, numbered from one, gives
the sign $(-1)^{k-s+k-1-r}=(-1)^{r+s+1}$ multiplying the
two-row alternating minor. More generally times is right
multiplication in coefficient order, so applying first $P$ then
$Q$ gives $P Q$. Both physical products are even and can also
be written on the left.

For $1-t\eta_u\eta_v$ the operator shifts the appended $f$ by
a contraction with $t((u\cdot f)v-(v\cdot f)u)$. The extra term
with three contractions vanishes by repetition. The shifts add
under products, since the even actions commute with contraction.
The packed sweep uses every physical coordinate exactly once,
with $2r\le12n^4$ at each stage. Its sum gives $fC$ for $P$
and $-fC$ for $Q$.

**Source order.** The tilt $T$ multiplies degree $k$ by $(-i)^k$.
Moving it across $R$ costs $-i$ and across $L$ costs $i$.
Consequently $T\,\mathrm{sourceAction}(Q)$ intertwines each raw
append with $-i\,x_C(f)$. For the original $W$ this gives
the following identities as coefficient functionals, writing
$\ell$ for the ordered list of rows and $k$ for its length.

$$
 B=W\circ T,\quad Z=B Q,\quad B=Z P,\qquad
 Z(\operatorname{blade}\ell)=(-i)^k W(\operatorname{visit}_C(\ell,1)).
$$

On even degrees $(-i)^k=(-1)^{k(k-1)/2}$, the original left-source
sign. The raw odd coefficients vanish. Centered odd coefficients
also vanish by parity of $x_C$ and evenness of $W$. At degree
two the field shift on $(f,g)$ is $(gC)\cdot f=-fCg^T$ times
the vacuum. The left-source shift therefore has the opposite
sign. The constant term stays the original vacuum at every rank.

The augmentation kills every nonempty blade. Applying the
opposite product to each tilted auxiliary gives this augmentation
by the last-slot equation. Cancellation then identifies the
two tilted Gaussian functionals themselves with $P$ and $Q$ acting
on the unit source, respectively for $G_C$ and $G_{-C}$.

**Replay.** I compared 19 U01, 96 finite-measure and 40 earlier
occupied module sources against both commits before reusing their
reviewed compiled files. I extracted the sixteen new sources from
Git into a fresh directory. LEAN_PATH began there and continued
with the author's pinned package paths. Package revisions matched
manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including
Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in ExteriorGaussian JointInjection ChargeGaussian AuxiliaryShift \
           AuxiliaryWords ContactFactor ContactShear PackedContractions \
           SingleShear ContactProduct ContactTransport SourcePhase \
           TwistedWord BareCharacteristic UnitSource AuxiliaryProducts
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All sixteen compilations passed. I matched 74 distinct theorem names
to axiom reports confined to propext, Classical.choice and Quot.sound.

**Independent checks.** I put the odd sources before all field
coordinates and directly multiplied the finite exponentials in
the joint Grassmann algebra. On four-slot skew examples of ranks
zero, two and four I extracted 336 coefficients, including complex
and repeated tests. Both product directions agreed and 54 coefficients
changed on centering.

Gaussian-integer exterior calculations tested
both shifts on all 256 masks in eight slots. I checked both source
products on 1,280 blades over ranks zero, two, four, six and eight
and both joint readings on 100 ordered words with 20,455 subset
assignments per direction. Nine nonzero examples had zero vacuum.
Separate matrix tests included 192 shifts with general first
functionals, including odd readings, and 168 direct comparisons
with exterior coefficient multiplication.

In 33 side-two numerical cases with all four spin seams, I compared
augmented Pfaffians before and after adding the independent 192
auxiliary slots. Flat, weakly perturbed and commuting holonomy
links included numerical nullity eight. The maximum absolute
error for the two shifts was below $10^{-15}$ and for the standalone
auxiliary readings below $10^{-14}$.

**Limits.** These are pointwise identities for the original and
centered characteristic functions. The physical application uses
even nonzero side. The contact conversions themselves need no
admissibility or invertibility of the original matrix. No
identification of $Z$ with a phase-fixed occupied ket, Hilbert
isometry, adjoint, integrated bound or supplier decision follows
from this review.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
