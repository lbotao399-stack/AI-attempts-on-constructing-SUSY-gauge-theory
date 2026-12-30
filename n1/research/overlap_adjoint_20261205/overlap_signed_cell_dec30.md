# Signed cell transport and the two occupied Gram inverses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 /root, derivation and replay,
30 December 2026 UTC. Adjoint overlap C16–C17, Xu U03–U04.
[Input 3518492c](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3518492c72dfc216510ae240ce2298cc3451d766).
[Lean](SignedCell/README.md).

Use [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=968),
pp. 968–972, Lemma 119.2 and (119.17)–(119.21).
The two completed Grams in that proof test injectivity and surjectivity separately.
Here the transfer is [rectangular (1)–(3)](overlap_occupied_determinant_dec24.md).
For [curvature (3), (5), (6)](overlap_occupied_curvature_dec24.md)
we prove the endpoint estimates in the spectral disk around zero,
using the weights of the [curved inverse](../mass_gap_u03_actual_occupied_Gram_inverse_dec29/ActualStationaryCurvedGramInverse948.lean).
The free frame, plaquette, link and graph hypotheses are given below.
The full connected sets of links and the enclosing contour are separate problems.

## 1. The integer lift

Let $m$ be the coarse period, $L$ the block side, both positive integers.
A coarse site $x$ and fine offset $i\in\{0,\ldots,L-1\}^4$ give
the fine site $Lx+i$ of period $mL$. Put a coarse slot at offset zero.
A coarse displacement $r\in\mathbb Z^4$ from offset $i$ to offset $j$
has fine displacement $Lr+j-i$. The endpoints on the cover telescope,
$$
 (Lr+j-i)+(Ls+k-j)=L(r+s)+k-i .
$$
For fixed $i$, Euclidean division of each component of $z+i$ by $L$
gives the unique $(j,r)$ with $z=Lr+j-i$. For fixed $j$ apply the
same division to $-z+j$. This gives both bijections in
[sites](SignedCell/SignedCellSites.lean) and
[projector](SignedCell/SignedCellProjector.lean).

For a period $m$, $[x]_m$ denotes the representative with each
coordinate in $\{0,\ldots,m-1\}$. For each axis $\mu$ the winding obeys
$$
 \frac{L[x]_{m,\mu}+i_\mu+Lr_\mu+j_\mu-i_\mu
           -L[x+r]_{m,\mu}-j_\mu}{mL}
 =\frac{[x]_{m,\mu}+r_\mu-[x+r]_{m,\mu}}m .
$$
The product of the four unit characters to these integer powers
is unchanged. The physical antiperiodic signs set all four characters
to $-1$. A magnetic gauge seam belongs to the links and is kept
separate. Reversal conjugates the spin phase and reverses the path.
Reversing the coordinate order permutes the 24 orders.
Consequently for the averaged lift $\mathcal V$,
$$
 \mathcal V(1)=1,\qquad
 \mathcal V(F)^\dagger=\mathcal V(F^\dagger).
 \tag{1}
$$
Here $F$ is a free cell symbol. The second identity uses the reflected
continuation $F(\bar z)^\dagger$ at complex momentum $z$.

For each kernel use $d$ equal to the shortest fine torus distance
of the two endpoints. Write $\|\,\cdot\,\|_a$ in this note for the
larger of the absolute row and column sums weighted by $e^{ad}$,
maximized over the remaining endpoint. These are the two inequalities
in `Both`. Spin and color are included in the sums. Concatenation
and the triangle inequality give submultiplicativity. A weight on
a connected set of all links read by a term can exceed this weight
even when $d=0$.

## 2. Products and analytic bounds

Let $\delta\ge0$ bound the operator norm of each signed elementary
adjoint plaquette minus the identity, as in `loops`. This is the
adjoint bound throughout. A fundamental cap must first be converted.
A cover path to $Lr+j-i$ has length at most $L(4+|r|_1)$.
Let $t\ge1$ bound twelve times the number of slots of each of the
source, intermediate and target cells. Use the largest spin-block
operator norm over the two slot labels for each Fourier coefficient.
Assume for $a>0$
$$
 t\sum_{\substack{r\in\mathbb Z^4\\\mathrm{cover\ displacements}}}
 e^{2aL(4+|r|_1)}\|\widehat F(r)\|\le C
$$
and the corresponding bound $C'$ for $G$.
For the sum $d'$ of the two length bounds, the path sorting estimate
is $2\delta(d')^2$. The phase is common to both paths. Since
$$
 e^{ad'}(d')^2\le\frac4{a^2}e^{2ad'},
$$
absolute summation in the two displacements and Fourier convolution
give [`symbol_product`](SignedCell/SignedCellProduct.lean),
$$
 \|\mathcal V(F)\mathcal V(G)-\mathcal V(FG)\|_a
 \le \frac{8\delta}{a^2}CC'.
 \tag{2}
$$
The two factors $t$ cover the intermediate slots and the free endpoint.
No sum over a period is estimated by the volume.

Suppose $t\le TL^4$ and the periodic holomorphic symbol has operator
norm at most $D$ on a strip of width $c$. Choose $b>0$ with
$4b\le c/2$, and $a=b/L^3$. Moving each contour by $3b/L^2$
with the sign of the corresponding Fourier index gives
$$
 \|\widehat F(r)\|\le16D e^{-3b|r|_1/L^2},\qquad
 \sum_{\substack{r\in\mathbb Z^4\\\mathrm{cover\ displacements}}}
 e^{-b|r|_1/L^2}\le\left(\frac{2(1+b)}b\right)^4 L^8 .
$$
Thus the coefficient bound is
$$
 16D\,T e^{8b}\left(\frac{2(1+b)}b\right)^4 L^{12}.
 \tag{3}
$$
For an invertible square symbol with real inverse norm at most
$BL^2$, apply a norming linear functional to the vertical difference.
The four scalar Cauchy bounds give
$$
 \|F(z)-F(\operatorname{Re}z)\|
 \le 4\frac{D}{c/4}\frac{4b}{L^2},
 \qquad |\operatorname{Im}z|_\infty<4b/L^2 .
$$
Require $4B(D/(c/4))\,4b\le1/2$. The inverse exists throughout this
strip with norm at most $2BL^2$. Applying (3) on the displaced contour
now gives $32B\,T e^{8b}(2(1+b)/b)^4 L^{14}$.
See [`Strip.inverse_price`](SignedCell/SignedCellStrip.lean).

## 3. Physical projections

Use the native smooth family of odd widths $2k+1$ in
[the spectral construction](../mass_gap_native_smooth_band_gradient_20261228/NativeActualSmoothBand947.lean).
The native spin sign has Fourier coefficients $Q_k(r)$ (`QOp`).
Let $c$ be `nativeRate`, one fourth of the common strip width, and
let $\mathrm{nativeMoment}(j)$ be the fixed majorant in
[the sign estimates](../mass_gap_native_physical_sign_moments_star_twist_20261228/ActualNativePhysicalSignDefect.lean)
for
$$
 \sum_{\substack{r\in\mathbb Z^4\\\mathrm{cover\ displacements}}}
 (1+|r|_1)^j e^{c|r|_1}\|Q_k(r)\|.
$$
The [fine cell](SignedCell/SignedCellProjector.lean) takes the
coefficient $Q_k(Lr+j-i)$ in block $(i,j)$. For $z=Lr+j-i$,
$|r|_1\le4+|z|_1$. Thus the first moment after folding is bounded
in both directions by
$5e^{4c}\mathrm{nativeMoment}(1)$, by the bijections in §1.
The Schur estimate on the four spin components gives the free
fine sign norm bound $20e^{4c}\mathrm{nativeMoment}(1)$ on the strip.
No Fourier samples on a finite grid are substituted for the cover sum.

Write $P,H$ for the fine and coarse occupied projections.
In native spin coordinates the occupied projection is one minus
the positive spectral projection of the transported sign kernel.
The change to physical coordinates sends the native chirality
to minus physical chirality. Accordingly
[`signed_physical` and `signed_dirac`](SignedCell/SignedCellPair.lean)
give the positive projection for the negated pulled kernel
and the original half-overlap action. The two summands in the
pair $\mathcal P=P\oplus(1-H)$ use opposite signs.

Require the same loop cap on both lattices. The weighted square
defect at either scale is bounded by
$$
 \mathrm{loss}(\delta)=96\delta\,\mathrm{nativeMoment}(2)\,
                                      \mathrm{nativeMoment}(0).
$$
For $\mathrm{loss}(\delta)\le1/2$, the sign correction costs
at most $12\,\mathrm{nativeMoment}(0)\,\mathrm{loss}(1)\delta$
on a projection. This uses the factor $1/2$ in the projection and
$\mathrm{loss}(\delta)/(1-\mathrm{loss}(\delta))\le2\mathrm{loss}(\delta)$.
For each oriented coarse link require adjoint operator distance
at most $\delta$ to its straight fine segment. Replace each link
in a path in turn. Both products on either side have norm at most
one. Hence the error at displacement $r$ is at most $|r|_1\delta$,
with the phase from §1. If $0\le aL\le c$, the additional
[coarse cost](SignedCell/SignedCellCoarse.lean) is at most
$6e^{4c}\mathrm{nativeMoment}(1)\delta$.
The maximum of the two block bounds is at most the sum of the
sign cost and this coarse cost, denoted $\mathrm{coarseCost}\,\delta$.
The lift commutes exactly with the direct sum.

## 4. Two columns

For the [measured tree](SignedCell/SignedCellTree.lean), let $M$ be
the entering width and $L=3^n$. By [chain (7)](overlap_occupied_chain_dec24.md),
the coefficient of each offset is
$$
 w=L^{-2}\sqrt{\frac{M+1}{LM+1}},\qquad
 \frac{M+1}{LM+1}\frac{LM+1}{NLM+1}=\frac{M+1}{NLM+1}
$$
for a further width ratio $N$. At each level of the ternary tree,
read the four leading digits in increasing axis order, expanding
each step into a straight segment at its place value. Recurse on
the remainder. Euclidean division at the highest power of three
proves by induction that the displacement is $j$ and the length
is $|j|_1\le4L$. The averaged path has the same displacement.
Sorting gives an error $2\delta(4L)^2$ before multiplying by $w$.
The real free row $S_0$ repeats $w$ times the spin identity, so
$S_0S_0^\dagger=L^4|w|^2 1\le1$. Each row or column reads at most
$12L^4$ entries. Since $aL\le c$,
$$
 \|S\|_a\le12e^{4c}L^2,\qquad
 \|S-\mathcal V(S_0)\|_a\le384e^{4c}\delta L^4 .                 \tag{4}
$$

For the [smooth row](SignedCell/SignedCellStencil.lean), use
$w=L^{-2}/\sqrt L$. For three offsets $j_1,j_2,j_3$ in the cell,
put $u=j_1+j_2+j_3-2(L-1)$ componentwise. For each output offset
$i$ of the fourth box choose
$$
 r=-\left\lfloor\frac{i-u}{L}\right\rfloor,\qquad
 Lr+i=u+[(i-u)]_L .
$$
The remainder permutes the offsets for each fixed triple. This is
the centered fourfold convolution, with the factor $L^{-12}$ for
the three normalized averages. Each component of $r$ lies between
$-2$ and $2$. Its diagonal Fourier multiplier has norm at most
$e^{8c}$ on the strip. Thus averaging the translated rows preserves
the bound $e^{8c}$. The coefficient at $(r,i)$ is $w$ times the
fraction of triples giving that carry, times the spin identity.
At fixed $i$ these fractions sum to one, including if different
$r$ give the same torus site.

Use $S=\mathcal V(S_0)$ first. The weight is at most $e^{12c}$,
since $L(4+|r|_1)\le12L$. For fixed displacement the coarse
translation is a permutation. Summing the fractions first at
fixed offset gives the [two estimates](SignedCell/SignedCellColumn.lean)
$$
 \begin{aligned}
 \sup_x\sum_{\substack{y\\\mathrm{fine\ slots}}}
 e^{a d(x,y)}|S(x,y)|&\le12e^{12c} L^4|w|,\\
 \sup_y\sum_{\substack{x\\\mathrm{coarse\ slots}}}
 e^{a d(x,y)}|S(x,y)|&\le12e^{12c}|w| .
 \end{aligned}                                                     \tag{5}
$$
Slots here include site, spin and color. For the wave multiplier
$z$ with $|z-1|\le\delta\le1$ multiply both bounds by $2$ for
$zS$ and by $\delta$ for $zS-S$.
The symbol $Q_k$ above uses the smooth power eight in the squared
filter. Equation (4) also holds independently of the projection.
Applying the measured estimate to two measured bands requires
their own band estimates and matched free frame.

## 5. Compression

Let $U$ retain fine plus and coarse minus spin. In native coordinates
the retained fine components are $0,3$. For the incoming graph
$C_{\rm gr}$ require $\|C_{\rm gr}\|_a\le\delta$. Put
$$
 R=U
 \begin{pmatrix}
  1+C_{\rm gr}&S^\dagger\\ S(1+C_{\rm gr})&1
 \end{pmatrix},
 \qquad W=R\mathcal P .
$$
The two projections on the different lattices enter $\mathcal P$
once. On spin-blind columns this is precisely rectangular (1),(3)
with zero padding. Subscript zero denotes the corresponding free
symbol at zero graph and unit wave multiplier. The chiral mask
commutes with the lift on the left. By (1),
$$
 \|R-\mathcal V(R_0)\|_a
 \le \delta+\|S-\mathcal V(S_0)\|_a+\delta\|S\|_a .                \tag{6}
$$

The remaining real-momentum hypothesis in
[`PairData`](SignedCell/SignedCellGrams.lean) is
[`CornerFrame`](SignedCell/SignedCellChirality.lean).
At every real momentum require the two projections self-adjoint
and a matrix $Q$ with
$$
 W_0Q=U,\qquad QW_0=\mathcal P_0,\qquad
 W_0\mathcal P_0=W_0,\qquad \mathcal P_0Q=Q,\qquad \|Q\|\le BL.
 \tag{7}
$$
The two completed Grams are $Z=WW^\dagger+1-U$ and
$Z'=W^\dagger W+1-\mathcal P$. The free inverses are
$Q^\dagger Q+1-U$ and $QQ^\dagger+1-\mathcal P$. For example
$$
 (W_0^\dagger W_0+1-\mathcal P_0)(QQ^\dagger+1-\mathcal P_0)
 = W_0^\dagger Q^\dagger+1-\mathcal P_0=1 .
$$
For either inverse the norm is bounded by $(B^2+1)L^2$.
Consequently for $(B^2+1)L^2|\omega|\le1/2$ the shifted
free inverse has norm at most $2(B^2+1)L^2$.

Use $t=24L^4$. Take the common strip bound $D$ for $R_0,\mathcal P_0,U$
from [`cellCap`](SignedCell/SignedCellRow.lean), and $E\delta L^{18}$
for the two errors from (6) and §3. This includes (4) or (5).
Apply §2 to the products as free symbols, using
$D^4+1+D+1$ for all direct symbols including the shifted Grams.
Denote the direct bound in (3) by $C L^{12}$, and the shifted
inverse bound from §2 by $C' L^{14}$. For a product with both
errors at most $E\delta L^{12+d}$, $d\ge6$, $\delta L^d\le1$,
the two single replacements, their product and (2) cost at most
$$
 \left[E(C+E)+CE+8C^2/b^2\right]\delta L^{24+d}.
$$
Apply this first with $d=6$ for $W$, then with $d=18$ to $W$ and
its adjoint, using the first bracket for the new error constant.
Adding $E$ for the complementary projection gives
$\mathrm{gramCost}(b,C,E)$ in [`gram_compare`](SignedCell/SignedCellAdjoint.lean).
Hence for either Gram, denoted here by $Z$, and
$VQ=\mathcal V((Z_0-\omega)^{-1})$,
$$
 \begin{aligned}
 \|Z-\mathcal V(Z_0)\|_a
 &\le \mathrm{gramCost}(b,C,E)\delta L^{42},\\
 \|1-(Z-\omega)VQ\|_a
 &\le 8CC'\delta L^{32}/b^2+
       \mathrm{gramCost}(b,C,E)C'\delta L^{56}\\
 &\le \left(8C/b^2+\mathrm{gramCost}(b,C,E)\right)C'\delta L^{56}.
 \end{aligned}                                                     \tag{8}
$$
The lift of the identity gives exact cancellation of the shift.
Call the last bound $q$. Choose $b>0$ according to §2, then $\varepsilon>0$
so that $\delta L^{56}\le\varepsilon$ implies
$q\le1/2$, $\mathrm{loss}(\delta)\le1/2$ and $\delta L^{18}\le1$.
[`cell_threshold`](SignedCell/SignedCellRow.lean) makes these choices
independently of $m,L,k$ and the coarse band index, for fixed free
bounds. The weighted geometric series gives, simultaneously,
$$
 \|(Z-\omega)^{-1}\|_a\le2C'L^{14},\qquad
 \|(Z-\omega)^{-1}-VQ\|_a\le2C'L^{14}q .                           \tag{9}
$$
See [`PairData.resolvents`](SignedCell/SignedCellGrams.lean) and
[`Corrected`](SignedCell/SignedCellInverse.lean). In particular
the disk is excluded for both spectra. For physical links both
Grams are positive semidefinite. Invertibility gives
$\det Z>0$ for the completed target Gram. At $\omega=0$,
$$
 W(W^\dagger Z^{-1})=U,\qquad
 (W^\dagger Z^{-1})W=\mathcal P,\qquad
 \|W^\dagger Z^{-1}\|_{\rm op}^2<2(B^2+1)L^2 .                       \tag{10}
$$
Indeed $UW=W=W\mathcal P$, $ZU=WW^\dagger$,
$Z'W^\dagger=W^\dagger Z$ and $Z'\mathcal P=W^\dagger W$.
For the norm use $(W^\dagger Z^{-1})^\dagger W^\dagger Z^{-1}=UZ^{-1}$.

Equations (8)–(9) apply on the disk specified after (7).
Equation (10) uses its center.
They bound weighted endpoint sums at a held pair of fields.
The full support of a transported term, the logarithm on the
enclosing contour, and the integrated stationary history require
further estimates. Positivity here is for the Gram determinant.
The signed Majorana denominator and the nonzero physical chiral
reading require separate proofs.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
