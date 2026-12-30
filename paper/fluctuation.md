# The discarded gluino has a gap

[Step 7](claims.json) · [Wilson gap](regulator.md) · [Local expansions](locality.md) · [Sources](sources.md) · [Gauge fluctuations](gauge-fluctuation.md)

One blocking step goes from $3N$ matter sites per axis to $N$. Fix the
fine gauge field with all doublet plaquettes within $2^{-67}$ of the
identity. Use the massless overlap operator $D$ and the matrix $Q$ of
[`blockGluino`](../formal/overlay/Paper/Transport.lean). For every period
and every location of the antiperiodic cuts, the compression of $D$ to
$\ker Q$ has real part at least $2^{-58}$. This gives an inverse on the
discarded variables even when the full massless operator is singular.

## Where the seam enters

The cell of $x$ has center $3x+\mathbf 1$ and offsets
$r\in\{-1,0,1\}^4$. Transport to the center uses the ordered path
`toCell 2`, two gauge links for each gluino hop. The 81 transports in
a cell are real orthogonal on color and act trivially on spin.
Each has coefficient $1/9$. The cells partition the fine matter sites, so

$$
QQ^\dagger=1,\qquad Q^T=Q^\dagger,\qquad
Q\gamma_5=\gamma_5 Q,\qquad QC=CQ .
$$

The spin matrices in the last two identities act on the corresponding
lattices. The shift $T_i$ in the Wilson operator includes the seam sign.
**The transport in $Q$ omits that sign.** To compare them, transport
each value of a fine field $v$ back to its center without signs. Denote
the resulting array by $w(x,r)$ and the product of the omitted signs
along the same path by $\sigma(x,r)$. Let $u(x)$ be the center value.
Use the site, spin and color Hilbert norm and set

$$
\|\nabla v\|^2=
\sum_{\substack{i=0,\ldots,3\\\text{axes}}}\|(1-T_i)v\|^2 .
$$

Telescope the signed transport along the path. It has at most four
matter hops. A backward hop has the same error norm as the corresponding
forward one, since the signed transport is unitary. By Cauchy–Schwarz the
squared error on a path is at most four times the sum of the squared hop
errors. An edge belongs to at most 81 such paths, all in its own cell.
Thus

$$
\|w-\sigma u\|\le18\|\nabla v\|,\qquad
\|w\|=\|v\|,\qquad \|\sigma u\|=9\|u\|.
$$

The sum of 81 signs is an odd integer. Its absolute value is at least one.
Averaging the errors with coefficient $1/9$ has operator norm one, so

$$
\frac19\|u\|\le\|Qv\|+18\|\nabla v\|,
\qquad
\|v\|\le81\|Qv\|+1476\|\nabla v\|.
$$

This estimate also covers a seam through the center of a cell. Replacing
the sum of signs by 81 in that case would be incorrect.

The [Lean proof](../formal/overlay/Paper/CenterGap.lean) works with
squares. At each center the [odd sum](../formal/overlay/Paper/OddRow.lean)
gives, by squaring the first triangle inequality before using the path bound,

$$
\begin{aligned}
\|u\|^2&\le162\|Qv\|^2+162\|w-\sigma u\|^2,\\
\|v\|^2&\le162\|u\|^2+2\|w-\sigma u\|^2\\
&\le26244\|Qv\|^2+26246\cdot324\|\nabla v\|^2.
\end{aligned}
$$

The last factor $324$ follows also by fixing the offset. Sum the path
cost over centers, enlarge to all starting sites, and translate each
hop back to its origin. The axes on one path are distinct. Sum over
the 81 offsets and use the factor four from Cauchy–Schwarz.
[The path calculation](../formal/overlay/Paper/Walk.lean) includes
the change of origin on a backward step.

## Two small norms are incompatible

Take $\|v\|=1$. The polar decomposition of the shifted Wilson operator is
$D_W-1=(2D-1)|H_W|$, where $|H_W|=\sqrt{H_W^2}$.
The unitary $2D-1$ makes $D$ normal and gives
$(D+D^\dagger)/2=D^\dagger D$. By the [shift expansion](regulator.md)
the real part of $D_W-1$ is the Wilson term minus one. Hence

$$
\begin{aligned}
-1+\tfrac12\|\nabla v\|^2
&=\operatorname{Re}\langle v,(D_W-1)v\rangle\\
&=-\langle v,|H_W|v\rangle
  +2\operatorname{Re}\langle D^\dagger v,|H_W|v\rangle\\
&\le-\sqrt{1-30\epsilon}+26\|Dv\|.
\end{aligned}
$$

Here $\epsilon\le8\cdot2^{-67}=2^{-64}$ bounds the signed shift
commutators. Since $\sqrt{1-30\epsilon}\ge1-30\epsilon$,

$$
\|\nabla v\|^2\le60\epsilon+52\|Dv\|.
$$

If $\|Dv\|$ and $\|Qv\|$ were both at most $2^{-29}$, then

$$
1\le26244\cdot2^{-58}
+8503704\left(60\cdot2^{-64}+52\cdot2^{-29}\right)<1.
$$

Rescaling the vector gives the joint estimate

$$
2^{-58}\|v\|^2\le\operatorname{Re}\langle v,Dv\rangle+\|Qv\|^2.
$$

On $\ker Q$ the second summand vanishes. The argument uses the smaller plaquette
cap explicitly. The $1/1000$ in `IsCutoff` alone gives a weaker estimate.

## Gaussian integration without a full inverse

Let $B=1-Q^\dagger Q$ be the orthogonal projection onto the discarded
space. Extend the compressed operator by the identity on its complement,

$$
K=BDB+Q^\dagger Q,\qquad
\|K\|\le1,\qquad
\operatorname{Re}K\ge 2^{-58}1,\qquad \|K^{-1}\|\le2^{58}.
$$

The charge and chirality matrices commute with $B$. The relations
$D^TC=CD$ and $D^\dagger=\gamma_5D\gamma_5$ descend to $K$.
Use a real orthonormal basis of the discarded site and color space,
tensored with the original spin basis. In this basis $C$ restricts to a
nonsingular skew form. The discarded Gaussian divided by its value at
the identity is

$$
\frac{\operatorname{Pf}((CK)|_{\ker Q})}
     {\operatorname{Pf}(C|_{\ker Q})}
=\exp\!\left(\tfrac12\operatorname{Tr}\log K\right),
\qquad
\log K=\int_0^1(K-1)\big[(1-t)1+tK\big]^{-1}\,dt .
$$

Indeed for each $t$ the interpolated matrix has real part at least
$2^{-58}1$. The Pfaffian ratio squared is its determinant, by the
[finite Pfaffian calculation](sources.md). The determinant is positive
since it is real by chirality Hermiticity, nonzero and starts at one.
Differentiating the determinant along the segment gives its logarithmic
derivative as the trace of the displayed integrand. Both square roots
continue from one without zeros. This fixes the branch even in a sector
where $\operatorname{Pf}(CD)=0$.

For the retained column $v$ the effective operator $L$ is obtained by lifting it to the fine space via
$v'=Q^\dagger v-BK^{-1}BDQ^\dagger v$. Direct multiplication gives

$$
\begin{aligned}
Qv'&=v,\qquad BDv'=0,\qquad Dv'=Q^\dagger Lv,\\
L
&=QDQ^\dagger-QDBK^{-1}BDQ^\dagger .
\end{aligned}
$$

Write the integration variable as $v'+z$ with $Bz=z$. Relative to the
orthogonal splitting, this change is a triangular shear with unit
diagonal. The mixed terms vanish since $z^TCDv'=0$ and $CD$ is skew.
The two diagonal forms are $C L$ and the restriction of $CK$.
A polynomial insertion is evaluated on $v'+z$ and integrated term by
term. In particular, for an external odd source $\eta$ coupling as
$\eta^T(v'+z)$, the remaining multiplier after the discarded Gaussian
is divided out is

$$
\exp\!\left(\eta^T v'+
\tfrac12\eta^T B K^{-1} C^{-1} B\eta\right).
$$

The plus sign follows by translating $z$ by the negative of the inverse
discarded skew form applied to $B\eta$ in the completed square. No
division by the full fixed-field vacuum coefficient occurs.

## What survives on the coarse lattice

The lift is a bijection from $\ker L$ to $\ker D$ with inverse
$Q$. Indeed $BDv'=0$ determines the discarded part uniquely. The kernels
are invariant under $\gamma_5$ by chirality Hermiticity and normality
for $D$, and by the bijection and $Q\gamma_5=\gamma_5Q$ for the coarse
kernel. The two chiral multiplicities are preserved separately. Moreover

$$
\begin{aligned}
\operatorname{Re}\langle v,Lv\rangle
&=\operatorname{Re}\langle v',Dv'\rangle=\|Dv'\|^2
=\|Lv\|^2,\\
L^\dagger&=\gamma_5L\gamma_5,\qquad
L^T C=C L.
\end{aligned}
$$

The last two equations follow by taking the adjoint and transpose in
the Schur complement. Polarizing the first equality and multiplying
by $\gamma_5$ gives the same chiral relation as at the fine scale.
For the doubled field of [Step 11](sources.md#what-the-block-variable-measures),
$QC^{-1}Q^T=C^{-1}$, so the independent Gaussian contact factor passes
through this average unchanged.

The [three local sums](locality.md) for $D$ are uniform in the volume.
The matrices $Q,B$ use bounded stencils. The inverse argument there
applies to $(1-t)1+tK$ uniformly for $0\le t\le1$ by its singular value
bounds $[2^{-58},1]$. Thus $K^{-1}$, the lift, $L$ and $\log K$
have all three bounds at a positive rate, also for every fixed order of
link differentiation. Taking the diagonal trace retains the support sum
per site, with at most the fixed spin and color dimension as a factor.
The extensive logarithm is a sum of local terms.

[The normalized integral](../formal/overlay/Paper/Discard.lean) and
[the chiral identities](../formal/overlay/Paper/CenteredIndex.lean)
use this $K$ and $L$. [Compare the Gaussian penalty](quadratic.md)
to see why its coarse contact differs.

This proves the fermionic estimate for **one step at a fixed gauge field**.
The argument has used the polar decomposition of the fine Wilson kernel.
The chiral relation for $L$ alone gives no such decomposition
with the same gradient bound at the next step.

## Locality of both centered fluctuation matrices in Lean

[Read the centered row on matter links](../formal/overlay/Paper/Stencil.lean).
A path to its site has at most four hops. An entry of $Q^TQ$ needs two
paths from the same center. It vanishes at separation greater than eight
and stays fixed if the links to radius eight around its row site stay
fixed. Each site belongs to just one cell. Only three colors can occur
at the shared center, so the absolute entry bound $3$ suffices.

Here is the [product estimate](../formal/overlay/Paper/NearProduct.lean)
used for $BDB$. For entries $A_{pq}$ suppose the bound is
$a r^{d(p,q)}$, and for their changes it is $a r^R$ if the gauge
fields agree through radius $R$ about $p$. Let the next matrix have
the same bounds with $b$ in place of $a$. The distance $d$ ignores
spin and color. Write $s=\sqrt r$, $0<r<1$. The common row and column
sum $M$ for $s^{d(p,k)}$ can be bounded by
$12(1+2\sum_{\substack{j\ge1\\\text{coordinate distances}}} s^{j/4})^4$
using the sum of coordinate distances divided by four as a lower
bound on the maximum. With the sum over intermediate sites and internal
components, the entry of the product is bounded by $abM s^{d(p,q)}$.

Vary the first factor. Its change costs $a r^R$, and the column sum of
the second is at most $bM$. Vary the second factor. For an intermediate
site $k$ at distance $j=d(p,k)\le R$, the two backgrounds agree around
$k$ to radius $R-j$. Otherwise use the two entry bounds. The cost,
including the first factor, is at most

$$
\begin{cases}
ab\,s^{2j+2(R-j)}\le ab\,s^R s^j,&j\le R,\\
2ab\,s^{2j}\le2ab\,s^R s^j,&j>R .
\end{cases}
$$

Adding both variations gives $3abM s^R$. Applying this twice to
$BDB$, and adding $Q^TQ$, gives the two hypotheses needed besides the
gap in [`controlled_of_gap`](../formal/overlay/Paper/Kernel.lean).
The penalized operator needs only addition.
[Both inverse and determinant estimates](../formal/overlay/Paper/CenterLocal.lean)
are uniform in volume and seam. The [real logarithms of the two
normalized Pfaffians](../formal/overlay/Paper/CenterLogs.lean) each
use half the real part of the determinant density. Agreement through
radius $2R+1$ in **fine** units suffices at the embedded row site.
