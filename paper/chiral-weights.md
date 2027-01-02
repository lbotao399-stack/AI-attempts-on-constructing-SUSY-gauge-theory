# Positivity of the physical bilinears at finite spacing

[Subtraction of six](sources.md#which-bilinear-is-odd) · [Eight flat zero modes](flat-modes.md) · [Continuum test](interaction.md)

At every finite volume, the massless expectation of a left and a
right bilinear is strictly positive for **any two sites**, including
coincidence. On the [index family](index-four.md) the separate means
vanish, so this is a connected correlation. A fixed gauge field can
still give zero. To prove the statement one needs both a common sign
and a positive set of fields where the numerator does not vanish.

The proof below uses the adjoint representation, the smooth Wilson
weight and the two-link operator of the [target](../formal/overlay/Paper/Target.lean).
It does not use a continuum construction or an assumption on the
November flow.

## One sign for every subset of pairs

At a fixed regular retained field write $D$ for the massless overlap,
$G=\gamma_5$ and $C$ for the target pairing. For each site, color and
chirality the [ordered pair](../formal/overlay/Paper/Symmetry.lean)
of spin labels is $(0,1)$ on the left and **$(3,2)$** on the right.
Write $p_i$ for the ordered product of the two generators in pair $i$.
There are $6N^4$ pairs. Their squares vanish and distinct pairs commute.

For a subset $s$ of pairs, let $P$ be the diagonal projection on both
slots of every chosen pair. Divide the coefficient with insertion
$\prod_{i\in s}(p_i-1)$ by the **fixed** unit-mass Berezin integral.
The $-1$ is the scalar term of the contact subtraction. Since
$1-p_i=e^{-p_i}$, this coefficient is

$$
\begin{aligned}
 c_s
 &=\frac{\operatorname{Berezin}\left(e^{\lambda^T CD\lambda/2}
        \prod_{i\in s}(p_i-1)\right)}
        {\operatorname{Berezin}(e^{\lambda^T C\lambda/2})}\\
 &=(-1)^{|s|}\frac{\operatorname{Pf}(C(D-P))}{\operatorname{Pf}C}.
\end{aligned}
$$

Here and below Pfaffians occur in ratios with identical order and
normalization. For $R=1-2P$, each chosen pair contributes $-1$ to
$\operatorname{Pf}(CR)/\operatorname{Pf}C$. Indeed changing the sign
of the first slot of each such pair gives a congruence from $C$ to
$CR$ with determinant $(-1)^{|s|}$. Thus

$$
 c_s=\frac{\operatorname{Pf}(C(D-P))}{\operatorname{Pf}(CR)},
 \qquad c_s^2=\det(D-P).
$$

The square alone does not give the sign. To fix it, write
$D=(1+V)/2$ with $V$ unitary. In this calculation $V$ is the polar
factor of the Wilson matrix. Both $C$ and $G$ commute with $R$.
Reflect both matrices and the operator together,

$$
 C'=CR,\qquad G'=RG,\qquad
 K=R(D-P)=\tfrac12(1+RV).
$$

Then $C'K=C(D-P)$ is skew, $G'K=G(D-P)$ is Hermitian, and
$C'G'=CG$ is real orthogonal. Moreover

$$
 \operatorname{Re}\langle v,Kv\rangle
 =\tfrac14\|v+RVv\|^2\ge0.
$$

To see reality directly set $J=C'G'$ and $H=G'K$.
The equations $H^\dagger=H$ and $H^T J=JH$ imply

$$
 \overline{JH}=JH^T=J(JH)J^T .
$$

The same identity holds with $H=G'$. Both Pfaffians acquire the same
factor $\det J$ under conjugation. Their ratio is real.
For $u>0$ replace $K$ by $K+u1$. Join it to $1$ by a straight segment.
The identities just used persist and the real part of the quadratic
form stays strictly positive on every nonzero vector. No matrix on
the segment is singular. The real ratio starts at one and never
vanishes. Letting $u\downarrow0$ gives

$$
 \boxed{c_s\ge0\quad\text{for every }s, \text{ including at zero modes}.}
$$

[Majorana](../formal/overlay/Paper/Majorana.lean) and
[Semidefinite](../formal/overlay/Paper/Semidefinite.lean) prove the
sign argument. [PairFlip](../formal/overlay/Paper/PairFlip.lean),
[PairSign](../formal/overlay/Paper/PairSign.lean) and
[PairSource](../formal/overlay/Paper/PairSource.lean) check the
congruence, reflection and ordered insertion.

## Which index can contribute?

If $c_s\ne0$, then $D-P$ is invertible even when $D$ is singular.
Using $GD+DG=2DGD$, $PG=GP$ and $P^2=P$, expand

$$
\begin{aligned}
 (D-P)(2GD-G)
 &=2DGD-DG-2PGD+PG\\
 &=GD-2PGD+PG=(G-2PG)(D-P).
\end{aligned}
$$

The two factors intertwined by $D-P$ have equal traces. Since
$\operatorname{tr}G=0$ this forces

$$
 \operatorname{tr}G(1-D)=\operatorname{tr}(GP)
 =2\left(\#\text{left pairs in }s-\#\text{right pairs in }s\right).
$$

The left side is the target lattice index.
[PairIndex](../formal/overlay/Paper/PairIndex.lean) proves this support
condition directly for $c_s$ and for products of bilinears at distinct
site and chirality labels. In particular the left–right pair receives
contributions only at index zero. The condition does not assert that
every such background contributes.

## The mass polynomial

For $m\ne1$, multiplication of the commuting factors gives

$$
 \prod_i[1+m(p_i-1)]
 =(1-m)^{6N^4}\exp\left(\frac{m}{1-m}\frac{\lambda^T C\lambda}{2}\right).
$$

The Pfaffian of a scalar multiple of a $12N^4$ by $12N^4$ matrix
has degree $6N^4$ in the scalar. Taking the top coefficient therefore
gives the [polynomial identity](../formal/overlay/Paper/MassSeries.lean)

$$
 \sum_{\substack{s\subseteq\{\text{all pairs}\}\\\text{pair subsets}}}
 m^{|s|}c_s
 =\frac{\operatorname{Pf}(C[m+(1-m)D])}{\operatorname{Pf}C}.
$$

It extends to $m=1$, where the sum of all $c_s$ is one.
The index condition forces every contributing degree to be at least
half the absolute index. Its parity equals that of half the index.
Thus the polynomial is even on the index-four family.
The empty subset has weight equal to the massless vacuum divided by
the unit-mass reference. Individual coefficients require no inverse.

## Distinct insertions and a bound with a gauge event

At site $x$ and chirality $u$, write $B_u(x)$ for the literal
`latticeField` bilinear. Including the subtraction gives

$$
 B_u(x)=2\sum_{\substack{j=0,1,2\\\text{adjoint colors}}}
             (p_{(x,j,u)}-1).
$$

Take $k$ distinct labels $(x_l,u_l)$. Opposite chiralities at one site
are allowed. For each assignment of colors $j_l$ there is one subset
$s=\{(x_l,j_l,u_l)\}$ of cardinality $k$. Two assignments give the
same subset only if they agree at every label. Thus the oriented
coefficient of the product is $2^k$ times a sum of **distinct**
$c_s$, between zero and $2^k$. For $m\ge0$ multiply by $m^k$ and keep
the other nonnegative terms of the mass polynomial for an upper bound.

For a measurable fine gauge factor $0\le H\le1$, denote the integral
of the oriented mass-$m$ vacuum times $H$ against the original fine
weight by $Z_m(H)$. Integrating the coefficient inequality yields

$$
\begin{aligned}
 0&\le\left\langle H\prod_{l=1}^k B_{u_l}(x_l)\right\rangle,\\
 m^k\left\langle H\prod_{l=1}^k B_{u_l}(x_l)\right\rangle
 &\le 2^k\frac{Z_m(H)}{Z_0(1)}.
\end{aligned}
$$

[ChiralSelection](../formal/overlay/Paper/ChiralSelection.lean),
[ChiralBound](../formal/overlay/Paper/ChiralBound.lean) and
[MassComparison](../formal/overlay/Paper/MassComparison.lean) prove
these bounds. At $m=1$ the numerator on the right is a pure gauge
integral. The bound leaves the volume dependence of the quotient
open. Taking $m=0$ would erase the left side for $k>0$.

For repeated labels the subset count fails already at one color,
$(p_i-1)^2=1-2p_i$. The argument gives no sign rule for that square.

## Two opposite chiralities

Assume first $\det D\ne0$. Use the contact-subtracted propagator
$K=D^{-1}-1$ in the rest of this calculation. Multiplying the two
overlap identities by the inverses gives

$$
\begin{aligned}
 GD+DG=2DGD &\ \Longrightarrow\ GK+KG=0,\\
 D+D^\dagger=2D^\dagger D &\ \Longrightarrow\ K^\dagger=-K .
\end{aligned}
$$

The real structure $J=CG$ satisfies $J\bar D=DJ$ and hence
$J\bar K=KJ$. Denote by $E$ the rectangular matrix reading out the
chosen slots. Thus $P=E^T E$, $EE^T=1$. The determinant identity
$\det(1-AB)=\det(1-BA)$ gives

$$
 \det(D-P)=\det D\,\det(1-ED^{-1}E^T)=\det D\,\det(-EKE^T).
$$

Choose one left pair at $x$ of color $j$ and one right pair at $y$
of color $l$. For this determinant take spin order $(0,1,2,3)$,
permuting rows and columns together. The three relations on $K$ give

$$
 EKE^T=\begin{pmatrix}0&B\\-B^\dagger&0\end{pmatrix},\qquad
 B=\begin{pmatrix}z&w\\-\bar w&\bar z\end{pmatrix},
$$

where $z=K_{(x,0,j),(y,2,l)}$ and $w=K_{(x,0,j),(y,3,l)}$ are matrix
entries. The last determinant is $(|z|^2+|w|^2)^2$. Positivity fixes
$c_s=c_\varnothing(|z|^2+|w|^2)$. In particular

$$
 \frac{\operatorname{Berezin}
 (e^{\lambda^T CD\lambda/2} B_+(x) B_-(y))}
 {\operatorname{Berezin}(e^{\lambda^T CD\lambda/2})}
 =4\sum_{\substack{j,l=0,1,2\\\text{adjoint color pairs}}}
   \left(|K_{(x,0,j),(y,2,l)}|^2+|K_{(x,0,j),(y,3,l)}|^2\right).
$$

[Propagator](../formal/overlay/Paper/Propagator.lean),
[SelectedMinor](../formal/overlay/Paper/SelectedMinor.lean),
[Opposite](../formal/overlay/Paper/Opposite.lean) and
[TwoPoint](../formal/overlay/Paper/TwoPoint.lean) check this expression.
Only the formula using $K$ requires an inverse. At a singular field
the undivided coefficient retains its sign. [Summing over the two
sites](susceptibility.md) gives a lower bound for the susceptibility
that survives the limit of small coupling.

For an exact example take the [flat family](flat-modes.md#rate-on-the-flat-family)
at $N=1$ and move only the fourth angle by $t$, with $u=\tan t$.
In the last color $D=1$. In the first two colors let $P$ project on
them and let $R$ act by $\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$
there, zero on the last color. The signed fourth shift is
$[(1-u^2)P+2uR]/(1+u^2)$ on the first two colors. The Wilson modulus
there is one. Consequently, restricted to these colors,

$$
 D=\frac{u^2+\gamma^3 R u}{1+u^2},
 \qquad K=-\frac{\gamma^3 R}{u}\quad (u\ne0).
$$

The two conjugate eigenvalues of the mass-$m$ operator have product
$(m^2+u^2)/(1+u^2)$ and multiplicity four each. The oriented vacuum
is $(m^2+u^2)^2/(1+u^2)^2$. The normalized left–right pair at
$m=0$, $u\ne0$, is $8/u^2$. The undivided coefficient with unit-mass
orientation is $8u^2/(1+u^2)^2$ and **vanishes** at $u=0$.
[Exact tests](check_chiral.py) multiply the exterior factors in the
original order for all 64 subsets, also checking the value 64 for
four bilinears at the singular field.

## One witness for all pairs of sites

At the [flat field](flat-modes.md) the vacuum and this two-point
numerator both vanish. Instead of dividing, take the coordinate
projection $P$ on the eight transverse slots with spins $0,1$ at $x$
and $2,3$ at $y$. Suppose $Dv=Pv$ there. Each constant transverse
spin and color vector $u$ satisfies $Du=0$. The identity for
$D+D^\dagger$ gives $D^\dagger u=0$. Therefore

$$
 \langle u,Pv\rangle=\langle D^\dagger u,v\rangle=0 .
$$

For each $u$ the left side is the single sampled component of $v$.
Thus $Pv=0$, $Dv=0$, and the eight sampled values determine a kernel
vector. Hence $v=0$ and $\det(D-P)\ne0$.

All these finitely many determinants remain nonzero on a common
neighborhood of the flat field. Choose a point on the
[nonsingular path](flat-modes.md#failure-on-a-set-of-positive-haar-measure)
inside it. If the displayed sum of squares vanished, the row of $K$
at $(x,0,0)$ would vanish on the right samples. It already vanishes
on all left samples by anticommutation. For the coordinate row $e$
at $(x,0,0)$ this implies

$$
 e K P=0,\qquad eP=e,\qquad
 (eD^{-1})(D-P)=e-e(1+K)P=0 ,
$$

contradicting $\det(D-P)\ne0$. This proves strict positivity at
the same field for all $x,y$. See
[SampleModes](../formal/overlay/Paper/SampleModes.lean),
[TwoWitness](../formal/overlay/Paper/TwoWitness.lean) and
[TwoNearby](../formal/overlay/Paper/TwoNearby.lean).

## Return to the fine Wilson integral

A nearby retained field has a nearby fine lift by
[replacing only the first links](retained.md#product-haar-measure).
Start with a positive lift, or with the
[disturbed lift](flat-modes.md#a-large-fine-plaquette-with-all-retained-plaquettes-flat)
to require a large fine plaquette. Its radius is strictly above the
threshold, so the indicator stays one in an open neighborhood.
The numerator is continuous there and nonnegative after fixing the
unit-mass orientation on the full support. A neighborhood of a strictly
positive value has positive Haar measure. The oriented integrated
vacuum is strictly positive. Thus for $H=1$ or that indicator,

$$
 \left\langle H B_+(x) B_-(y)\right\rangle>0.
$$

For two left sites $x\ne y$ and two right sites $z\ne t$, the
[four-insertion calculation](flat-modes.md#which-insertion-survives)
already gives a nonzero witness at the flat field itself. The same
argument gives the full correlation

$$
 \left\langle H B_+(x)B_+(y)B_-(z)B_-(t)\right\rangle>0.
$$

No connected subtraction is made for the four-point function.
For the two-point function take $H=1$ and the cutoff of
[`Wilson.index_cutoff`](../formal/overlay/Paper/PositiveCutoff.lean).
For every sufficiently large $B$ this fixes one cutoff before choosing
$M,k,\beta$ and the sites. At every side $N=\texttt{fine}(2MB,k)$,

$$
 \langle B_+(x)B_-(y)\rangle
 -\langle B_+(x)\rangle\langle B_-(y)\rangle
 =\langle B_+(x)B_-(y)\rangle>0.
$$

See [PositiveReading](../formal/overlay/Paper/PositiveReading.lean),
[TwoPositive](../formal/overlay/Paper/TwoPositive.lean),
[FourPoint](../formal/overlay/Paper/FourPoint.lean) and
[Connected](../formal/overlay/Paper/Connected.lean).
This is a finite statement for the full ensemble. It supplies neither
a lower bound uniform under rescaling nor the sector and short-distance
properties of [Step 22](interaction.md).
