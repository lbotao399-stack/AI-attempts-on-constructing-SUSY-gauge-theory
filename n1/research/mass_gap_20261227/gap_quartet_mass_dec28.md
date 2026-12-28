# The reduced Pfaffian and two scalar Haar estimates for the separated pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Task overlap-adjoint-20261205, U14 and U15. Input aed5f0728b6f8aea68e85f2de3c558637e1c4264.
Output in this note and [XuGap](../mass_gap_formal_20261227/XuGap).
No grade change.

This calculation concerns the original **fine** A and P integrals.
We obtain the actual scalar measuring how much pure four-mode weight
occurs in vacuum units and a continuous upper bound on the weight
lost by excluding close pairs. The latter only needs control after
integration. Neither scalar estimate at arbitrarily large depth is
assumed in the finite identities.

| Input | Blob | Use |
|---|---|---|
| [Pair inputs](gap_pair_inputs_dec28.md) | afb81c9d3287a364fa3ff5699e196641d5ac8dad | Physical conventions and (1)–(7) |
| [Pair §1](gap_twisted_pair_dec27.md) | 0f4334c04f2629329b591f6da73ff810f4751549 | Original source (2), saturation (3) and target (4) |
| [Band](gap_twisted_band_dec27.md) | e176c6c964288af87196c09aca8254ffd5346b38 | Reference and retained modes |
| [MagneticRows](../mass_gap_formal_20261227/XuGap/MagneticRows.lean) | 99743c8c7a4ed11f68c7b10ce929ebaecd246fd1 | Sum excluding a prescribed relation |
| [MagneticPartition](../mass_gap_formal_20261227/XuGap/MagneticPartition.lean) | f2b07d9079b369a0f9517a2afeb9f64e23be69a9 | Coarse profiles |
| [MagneticBoxes](../mass_gap_formal_20261227/XuGap/MagneticBoxes.lean) | d6ed5f1465d08577fa568280f502872b6dc9450d | Control by neighbourhoods |

## 1. Removing the complementary modes exactly

Take any even positive fine side $n$ and a matrix $D$ obeying the four
identities of Pair inputs §1. On the pure plus kernel write $K$ for
the orthogonal projection onto **all** its modes. In particular
$\Gamma K=K$. Grade hermiticity gives $D^*K=0$ and hence $KD=0$.
Define $B=D+K$. Then $B$ is invertible. Applying $K$ to $Bv=0$
gives $Kv=0$ and hence $Dv=0$, so $v=Kv=0$. The GW identity
persists because $K\Gamma K=K$ and the mixed products vanish.
The quaternionic antiunitary of square $-1$ preserves the kernel. In matrix form,
$K J\bar K=J\bar K$ by the kernel property. Transposing gives
$K J\bar K=K J$. This proves reality for $K$. Its charge symmetry
follows from reality, self-adjointness and the grade property.
Also $B-1=(D-1)(1-K)$, with $\|1-K\|\le1$. We have therefore proved
$$
 0 < R=\operatorname{Pf}_{\rm or}(CB)\le1,\qquad R^2=\det B .
 \tag{1}
$$
This defines the reduced Pfaffian with a fixed orientation independent
of any choice of frame.

For any real diagonal line mark $M$ supported on plus, use
$A=D+M(1-D)$ as before. Multiplying the GW identity for $B$ on both
sides by $B^{-1}$ shows that $B^{-1}-1$ anticommutes with $\Gamma$.
Set $X=M(B^{-1}-1)$, so $P_+X=X$ and $XP_+=0$. Then
$\det(1+X)=1$ by the rectangular determinant identity.
Using $DB^{-1}=1-K$ gives the exact factorization
$$
        A=(1+X)(1+(M-1)K)B .
 \tag{2}
$$
Indeed $X M=XK=0$. If $\dim_{\mathbb C}\ker D=4$, take an
orthonormal basis $E$ of the kernel, with $E^*E=1$ and $EE^*=K$.
Another cyclic determinant move gives
$$
         \det A=\det(E^*ME)R^2 .
 \tag{3}
$$
The four-column basis is constructed in Lean from the dimension
identity and is used only at a single fixed field.

[KernelFill](../mass_gap_formal_20261227/XuGap/KernelFill.lean),
[PlusShear](../mass_gap_formal_20261227/XuGap/PlusShear.lean),
[PlusCompression](../mass_gap_formal_20261227/XuGap/PlusCompression.lean),
[OrthonormalModes](../mass_gap_formal_20261227/XuGap/OrthonormalModes.lean),
[ModeProjection](../mass_gap_formal_20261227/XuGap/ModeProjection.lean),
[ZeroModeBlocks](../mass_gap_formal_20261227/XuGap/ZeroModeBlocks.lean),
[ReducedPfaffian](../mass_gap_formal_20261227/XuGap/ReducedPfaffian.lean).


## 2. An exact positive minor

For two line labels $p,q$ write $K_{pq}$ for the $2$ by $2$ block.
Reality and self-adjointness give
$$
 K_{pp}=t_p1,\quad
 K_{pq}=\begin{pmatrix}z&w\\-\bar w&\bar z\end{pmatrix},\quad
 K_{pq}K_{qp}=u_{pq}1,\qquad u_{pq}=|z|^2+|w|^2 .
$$
$K^2=K$ yields $\sum_q u_{pq}=t_p$. On minus lines $t_p=0$.
On all lines together $\sum_p t_p=\operatorname{Tr}K/2=2$.
In particular a zero first mass makes the entire corresponding row zero.

In (3) mark two distinct plus lines with unit weight. The four
rows of $E$ give a square matrix. Reverse the order of its two
Gram factors to compute the determinant of the principal block of $K$.
When $a=t_p>0$, left multiplication by
$\left(\begin{smallmatrix}1&0\\-K_{qp}&a1\end{smallmatrix}\right)$
gives an upper triangular block matrix with diagonal
$a1,(at_q-u_{pq})1$. Right multiplication of the result by the
adjoint of the same eliminating matrix exhibits
$a(at_q-u_{pq})$ as a Gram diagonal. Consequently
$$
 \det(E^*ME)=(t_pt_q-u_{pq})^2,\qquad t_pt_q-u_{pq}\ge0.
$$
The zero first mass case follows from the row identity. Positivity
from Pair inputs (2)–(5) now fixes the **unsquared** physical
coefficient as $R(t_pt_q-u_{pq})$. For $p=q$ the minor vanishes.
We use zero for a repeated line in the auxiliary diagnostic below.

Sum $t_p$ over the plus colours of site $x$ and $u_{pq}$ over those
of $x,y$ to define $w_x,b_{xy}$. Then
$$
 \sum_x w_x=2,\qquad \sum_y b_{xy}=w_x,\qquad
 0\le m_{xy}=w_x w_y-b_{xy},\qquad \sum_y m_{xy}=w_x .
 \tag{4}
$$
For separated profiles the coefficient of Pair inputs §4 is
$R\sum_{xy} f(x)g(y)m_{xy}$. To see its relation to Pair (3), put
$H_f=E^*fE$ and $\tau=\operatorname{Tr}_{\mathbb C}/2$.
Cyclicity gives $\tau H_f=\sum f(x)w_x$ and
$\tau(H_fH_g)=\sum f(x)g(y)b_{xy}$ by the displayed two-by-two
products. This last comparison is written here. The Lean calculation
uses the blocks directly.

[LineGram](../mass_gap_formal_20261227/XuGap/LineGram.lean),
[TwoLineGram](../mass_gap_formal_20261227/XuGap/TwoLineGram.lean),
[LineBessel](../mass_gap_formal_20261227/XuGap/LineBessel.lean),
[ModeElimination](../mass_gap_formal_20261227/XuGap/ModeElimination.lean),
[ModeMinor](../mass_gap_formal_20261227/XuGap/ModeMinor.lean),
[SiteProjection](../mass_gap_formal_20261227/XuGap/SiteProjection.lean),
[ProjectedSites](../mass_gap_formal_20261227/XuGap/ProjectedSites.lean),
[ProfileMinor](../mass_gap_formal_20261227/XuGap/ProfileMinor.lean).


## 3. Fixed partitions and discarded pairs

Let $f_i\ge0$ be a finite partition of unity on sites, $i\in I$.
For each $i$ discard a fixed set $B_i\subset I$, including every $j$
with overlapping supports. Set
$T_i=\sum_x f_i(x)w_x$, $U_{ij}=\sum_{xy}f_i(x)f_j(y)b_{xy}$.
The same four identities (4) hold after grouping with these
profiles, with minor $T_iT_j-U_{ij}$. This includes the generic
MagneticRows estimate when its local hypotheses hold.
In the actual orthonormal case we obtain the stronger estimate
$$
 2-\sum_i T_i\sum_{j\in B_i}T_j
 \ \le\ \sum_i\sum_{j\notin B_i}(T_iT_j-U_{ij})\ \le\ 2 .
 \tag{5}
$$
Indeed the total of all nonnegative minors is two and each removed
minor is at most $T_iT_j$. If the discarded mass is at most $\delta$
in each row the lower bound is $2(1-\delta)$. For example, if every
discarded support for $i$ lies in a window $A_i$, $w_x\le\rho$ and
$|A_i|\rho\le1/4$, the bound is $3/2$. No constraint on a preferred
pair of colours is needed.

[RetainedMass](../mass_gap_formal_20261227/XuGap/RetainedMass.lean),
[ExactProfileMass](../mass_gap_formal_20261227/XuGap/ExactProfileMass.lean).


## 4. Scalar weights continuous across rank changes

For all $D$ form $H_{xy}$ by summing the **ordered** distinct-line
coefficients of Pair inputs (2) over the two plus colour labels at $x,y$.
Each label ranges independently over all three colours. This includes different colours at the same site
in the auxiliary diagnostic. There is no coincident contribution
to the physical retained tests. The extension is continuous since
each coefficient is a polynomial followed by taking the real part.
For $x=y$, the ordered four-slot term with the same line repeated
is zero by alternation. Removing a repeated line therefore subtracts
two one-line contacts and a vacuum term in the ordered expansion.
Colour orthogonality proves that the resulting sum is gauge invariant
even at the diagonal. For $x\ne y$ the formula agrees with the
physical site summation in Pair inputs §4, with the two
ordered slots at each site.

Define
$$
 \rho_4(D)=\tfrac12\sum_{xy}H_{xy}(D),\qquad
 L_B(D)=\max_i\sum_{j\in B_i}\sum_{xy}f_j(x)H_{xy}(D) .
 \tag{6}
$$
For these finite partitions $I$ is nonempty. By the preceding
calculation $H_{xy}=Rm_{xy}$ on the pure four-plus sector. On
every other rank or chirality all distinct-line terms vanish by
Pair inputs (5). Thus $\rho_4=R$ on that sector, zero elsewhere.
In particular $0\le\rho_4\le1$. On the same sector
$L_B=R\max_i\sum_{j\in B_i}T_j$. Every expression in (6) is continuous
and gauge invariant, without needing a measurable choice of a zero
basis or division by a Pfaffian. Writing $J$ for the actual
unscaled separated coefficient gives the all-rank bound
$$
 2(\rho_4-L_B)\le\sum_i\sum_{j\notin B_i} J(D; f_i,f_j)\le 2\rho_4.
 \tag{7}
$$
The lower estimate can be negative on an individual configuration.

[QuartetDensity](../mass_gap_formal_20261227/XuGap/QuartetDensity.lean),
[QuartetSupport](../mass_gap_formal_20261227/XuGap/QuartetSupport.lean),
[QuartetGauge](../mass_gap_formal_20261227/XuGap/QuartetGauge.lean),
[DiscardMass](../mass_gap_formal_20261227/XuGap/DiscardMass.lean),
[WeightedPairSum](../mass_gap_formal_20261227/XuGap/WeightedPairSum.lean),
[QuartetHaar](../mass_gap_formal_20261227/XuGap/QuartetHaar.lean).


## 5. Two scalar tests at the cutoff

With $W_b,Z_b,\mu$ as in Pair inputs §4 and real scale $r$, put
$$
 F_4=\int W_b \rho_4\,d\mu,\qquad F_B=\int W_b L_B\,d\mu,\qquad
 \sigma_4=r^2 F_4/Z_b .
$$
These are computed against the original link measure. In particular
$F_4>0$ iff **one** field with positive $W_b$ has pure four-dimensional
plus kernel. This follows directly from continuity and full Haar support.
Use either A or P. Integrating (7) yields
$$
 2r^2(F_4-F_B)/Z_b\ \le\
 Q=\sum_i\sum_{j\notin B_i}\frac{Y_b(r f_i,r f_j)}{Z_b}
 \ \le\ 2\sigma_4 .
 \tag{8}
$$
Thus a uniform lower bound for $\sigma_4$ is necessary for one
uniformly positive retained term, since all retained terms are
nonnegative. A sufficient pair of estimates for a positive retained
sum is
$$
              \sigma_4\ge c>0,\qquad F_B\le\delta F_4,\qquad \delta<1 .
 \tag{9}
$$
They imply $Q\ge2(1-\delta)c$. Equation (9) allows exceptional
configurations with highly concentrated zero modes. Any common
positive factor used to compensate the integrals cancels in (8)–(9).

Along a nontrivial cutoff filter the side, samples, coupling and scale
can vary. Let the test partition and separation conditions hold
eventually, with $I,B_i$ fixed. If (9) holds eventually, **one fixed**
retained pair exceeds $(1-\delta)c/|I|^2$ frequently. Otherwise all
terms are eventually at most this amount at once, bounding $Q$ by
half its required lower bound. If all retained readings converge along
that filter, their finite sum keeps its lower bound and at least one
limiting reading is strictly positive. There is no selection of the
profile based on the sampled field.

[OriginalProfileSum](../mass_gap_formal_20261227/XuGap/OriginalProfileSum.lean),
[OriginalPairBounds](../mass_gap_formal_20261227/XuGap/OriginalPairBounds.lean),
[QuartetMassTest](../mass_gap_formal_20261227/XuGap/QuartetMassTest.lean),
[FixedProfilePair](../mass_gap_formal_20261227/XuGap/FixedProfilePair.lean),
[OriginalPairFilter](../mass_gap_formal_20261227/XuGap/OriginalPairFilter.lean).


## 6. Verification and scope

The 28 new modules have 128 audited declarations. Each was checked
individually in dependency order with Lean 4.19 at trust zero, with
only propositional extensionality, classical choice and quotient
soundness among reported axioms. The older partition modules were
also recompiled. The complete project replay is a separate check.

For the intended application take the scalar of Pair (2) as $r$.
Its identification with the actual transported source still needs the
reference calculation. Equations (8)–(9) supply a different sufficient
criterion solely in fine variables. There is no proof here of (9),
convergence of the retained readings, the actual charged reference,
or their transfer to a pure physical sector of the primary theory.
No assumption about conditional coarse histories was used to exchange
a fine integral for a terminal one. U1 stays open.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
