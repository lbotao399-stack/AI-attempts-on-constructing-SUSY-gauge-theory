# The discarded gluino has a gap

[Step 7](claims.json) · [Wilson gap](regulator.md) · [Local expansions](locality.md) · [Sources](sources.md) · [Gauge fluctuations](gauge-fluctuation.md)

One blocking step goes from $3N$ matter sites per axis to $N$. Fix the
fine gauge field with all doublet plaquettes within $2^{-67}$ of the
identity. Use the massless overlap operator $D$ and the matrix $Q$ of
[`blockGluino`](../formal/overlay/Paper/Transport.lean). For every period
and every location of the antiperiodic cuts, the compression of $D$ to
$\ker Q$ has real part at least $2^{-64}$. This gives an inverse on the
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

If $\|Dv\|$ and $\|Qv\|$ were both at most $2^{-32}$, we would have

$$
\|\nabla v\|^2\le60\cdot2^{-64}+52\cdot2^{-32}<2^{-26},
\qquad
1\le81\cdot2^{-32}+1476\cdot2^{-13}<1 .
$$

It follows that $\operatorname{Re}\langle v,Dv\rangle=\|Dv\|^2>2^{-64}$
on the unit sphere in $\ker Q$. The argument uses the smaller plaquette
cap explicitly. The $1/1000$ in `IsCutoff` alone gives a weaker estimate.

## Gaussian integration without a full inverse

Let $B=1-Q^\dagger Q$ be the orthogonal projection onto the discarded
space. Extend the compressed operator by the identity on its complement,

$$
L=BDB+Q^\dagger Q,\qquad
\|L\|\le1,\qquad
\operatorname{Re}L\ge 2^{-64}1,\qquad \|L^{-1}\|\le2^{64}.
$$

The charge and chirality matrices commute with $B$. The relations
$D^TC=CD$ and $D^\dagger=\gamma_5D\gamma_5$ descend to $L$.
Use a real orthonormal basis of the discarded site and color space,
tensored with the original spin basis. In this basis $C$ restricts to a
nonsingular skew form. The discarded Gaussian divided by its value at
the identity is

$$
\frac{\operatorname{Pf}((CL)|_{\ker Q})}
     {\operatorname{Pf}(C|_{\ker Q})}
=\exp\!\left(\tfrac12\operatorname{Tr}\log L\right),
\qquad
\log L=\int_0^1(L-1)\big[(1-t)1+tL\big]^{-1}\,dt .
$$

Indeed for each $t$ the interpolated matrix has real part at least
$2^{-64}1$. The Pfaffian ratio squared is its determinant, by the
[finite Pfaffian calculation](sources.md). The determinant is positive
since it is real by chirality Hermiticity, nonzero and starts at one.
Differentiating the determinant along the segment gives its logarithmic
derivative as the trace of the displayed integrand. Both square roots
continue from one without zeros. This fixes the branch even in a sector
where $\operatorname{Pf}(CD)=0$.

For the retained column $v$ define its lift to the fine space by
$v'=Q^\dagger v-BL^{-1}BDQ^\dagger v$. Direct multiplication gives

$$
\begin{aligned}
Qv'&=v,\qquad BDv'=0,\qquad Dv'=Q^\dagger D_{\rm eff}v,\\
D_{\rm eff}
&=QDQ^\dagger-QDBL^{-1}BDQ^\dagger .
\end{aligned}
$$

Write the integration variable as $v'+z$ with $Bz=z$. Relative to the
orthogonal splitting, this change is a triangular shear with unit
diagonal. The mixed terms vanish since $z^TCDv'=0$ and $CD$ is skew.
The two diagonal forms are $C D_{\rm eff}$ and the restriction of $CL$.
A polynomial insertion is evaluated on $v'+z$ and integrated term by
term. In particular, for an external odd source $\eta$ coupling as
$\eta^T(v'+z)$, the remaining multiplier after the discarded Gaussian
is divided out is

$$
\exp\!\left(\eta^T v'+
\tfrac12\eta^T B L^{-1} C^{-1} B\eta\right).
$$

The plus sign follows by translating $z$ by the negative of the inverse
discarded skew form applied to $B\eta$ in the completed square. No
division by the full fixed-field vacuum coefficient occurs.

## What survives on the coarse lattice

The lift is a bijection from $\ker D_{\rm eff}$ to $\ker D$ with inverse
$Q$. Indeed $BDv'=0$ determines the discarded part uniquely. The kernels
are invariant under $\gamma_5$ by chirality Hermiticity and normality
for $D$, and by the bijection and $Q\gamma_5=\gamma_5Q$ for the coarse
kernel. The two chiral multiplicities are preserved separately. Moreover

$$
\begin{aligned}
\operatorname{Re}\langle v,D_{\rm eff}v\rangle
&=\operatorname{Re}\langle v',Dv'\rangle=\|Dv'\|^2
=\|D_{\rm eff}v\|^2,\\
D_{\rm eff}^\dagger&=\gamma_5D_{\rm eff}\gamma_5,\qquad
D_{\rm eff}^T C=C D_{\rm eff}.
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
applies to $(1-t)1+tL$ uniformly for $0\le t\le1$ by its singular value
bounds $[2^{-64},1]$. Thus $L^{-1}$, the lift, $D_{\rm eff}$ and $\log L$
have all three bounds at a positive rate, also for every fixed order of
link differentiation. Taking the diagonal trace retains the support sum
per site, with at most the fixed spin and color dimension as a factor.
The extensive logarithm is a sum of local terms.

This proves the fermionic estimate for **one step at a fixed gauge field**.
The argument has used the polar decomposition of the fine Wilson kernel.
The chiral relation for $D_{\rm eff}$ alone gives no such decomposition
with the same gradient bound at the next step.
