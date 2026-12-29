# A resolved six-slot contribution with fixed bare weights

This is a finite obstruction to inferring an unprojected bound
for two endpoints from the moment and charge inputs alone.
It has a single positive Majorana vacuum, paired Weyl blocks and
the overlap circle. It does **not** realize a Wilson link ensemble,
the fitted adjoint comparison, the November transfer or the
physical continuum hierarchy. This distinction is essential.

## 1. The draw and the unfiltered estimates

Take a height unit $b>0$, $0<w\le1$ and bare mass $m=b y$,
$0\le y\le w$, with $m<1$. The small height parameter is $bw$.
Use two blocks of [Sharpness (1)](../overlap_adjoint_20261205/CriticalHeights/sharpness.md)
at $t=bw,2bw$. Write $I$ for a two by two identity and
$J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
In each quartet the first two slots are positive and the last two
negative. Thus
$$
  Q=\begin{pmatrix}0&I\\-I&0\end{pmatrix},\quad
  D(t)=(t^2+tQ)/(1+t^2),\qquad C^{-1}=\mathrm{diag}(J,-J).
$$
Both heights are strictly positive. Use one optional extra
quartet $D=1$ for §3. The event vacuum is
$p_m=\prod_t(t^2+m^2)/(1+t^2)$. Give this draw bare weight
$w^2/p_0$. Give a complementary draw $D=1$ on the whole space
bare weight $1-w^2$. These weights can be normalized together.
They are fixed **before** varying $m$. With
$A=w^2+y^2,\ B=4w^2+y^2$ the unnormalized event weight,
vacuum divisor and probability are
$$
 q=w^2 p_m/p_0=AB/(4w^2),\qquad
 Z=1-w^2+q=1+5y^2/4+y^4/(4w^2),\qquad \pi=q/Z.
$$
Here $1\le Z\le3$. On the complementary draw the centered
covariance is zero.

Take the four unfiltered retained rows
$u_i=\sqrt b(e_i,e_i,0)$ in the displayed ordering, with $e_i$
a coordinate row of a quartet. Put
$$
 d_1=y/A,\ d_2=y/B,\quad z_1=w/A,\ z_2=2w/B,\quad
 D_*=d_1+d_2,\quad Z_*=z_1+z_2 .
$$
The block contributions to the retained skew matrix are
$\left(\begin{smallmatrix}d_jJ&z_jJ\\z_jJ&-d_jJ\end{smallmatrix}\right)$.
The two positive complete sums of [Columns](columns.md) are
$O=2D_*$ and $E=1+D_*^2+Z_*^2$ on this draw. Direct multiplication
gives
$$
 q O = 5y/2+y^3/w^2,\qquad
 q(E-1)=9/4+y^2/w^2.
$$
In particular $\mathbb E O\le4y$ and $\mathbb E E\le5$.
The row squared norm is $2b$. Each row has
$\mathbb E\|u_iK_m\|^2=\pi(A^{-1}+B^{-1})/b\le2/b$.
These are the scalings of the sharp first derivative and the
comparison, even with a **constant** in the row estimate.

## 2. Filter two external endpoints independently

Use the list $(u_1,u_4,u_1,u_2,u_3,u_4)$ with the first
endpoint projected onto the first height and the second onto the
second height. Every remaining slot stays uncut.
The projected endpoints have zero mutual contraction. On the
remaining block the two rows above the diagonal block are
$(0,d_1,0,z_1)$ and $(-z_2,0,d_2,0)$.
The Pfaffian of all six rows in order is
$$
 \begin{aligned}
 W &=
 D_*(d_1 z_2+z_1 d_2)+Z_*(z_1 z_2-d_1 d_2)\\
   &=z_2(d_1^2+z_1^2)+z_1(d_2^2+z_2^2)=3w/(AB).
 \end{aligned}
$$
Thus a **single** cell contributes
$$
                 \pi W=3/(4wZ)\ge 1/(4w) .                         \tag{1}
$$
There has been no choice of signs inside a Pfaffian.
The uncut list vanishes by repetition. More precisely the full
two-by-two array of the two heights is
$\left(\begin{smallmatrix}-W&W\\W&-W\end{smallmatrix}\right)$.
Every row and column sum is zero by repetition of the other endpoint.

For example set the height unit $b=a/x$, $w=1/x$ and $y=x\rho$
as on the order of scales of [Transfer](transfer.md). The range
$y\le w$ holds eventually. Equation (1) grows at least linearly
in $x$. Physical centered scaling multiplies it by $(1-m)^3$.
The vacuum and complete formulas above are polynomial in $y$
with coefficients bounded by fixed powers of $x$. They have
the small-radius Taylor control for the odd reading, with zero
additional extracted scalar. The event is polynomially deep,
at heights of order $a/x^2$. This construction does not give
divergence inside every narrower annulus.

## 3. Independent rows with a uniformly conditioned whole Gram

The same growth holds with **six distinct independent coordinates**
on a single retained matrix. Keep all $u_i$ and add
$$
 u'_i=
 \begin{cases}
  \sqrt b(e_i,(1+w)e_i,e_i),&i=1,2,\\
  \sqrt b((1+w)e_i,e_i,e_i),&i=3,4.
 \end{cases}
$$
On both draws these are the same eight rows. Within the two
positive blocks alone they already have rank eight, by subtraction
of $u_i$. In the full space each coordinate block of the row Gram
divided by $b$ has determinant $2+w^2$ and trace at most eight.
Hence the whole normalized Gram has a positive uniform lower
bound and a finite uniform upper bound. All rows have the same
order of norm and of inverse estimate as before. The additional
unit block never contributes a centered contraction.

In §2 replace just the first two occurrences by $u'_1,u'_4$.
The chosen cell is unchanged. In the uncut word subtract the
original rows, which leaves the **opposite** off-diagonal
cell times $w^2$. Its unnormalized mean is $3w/4$ and its
normalized mean tends to zero. The spectator charge is zero.

Here is why increasing the retained roster preserves the hypotheses.
All complete subsets have at most four lines. For a subset of
$k$ lines with $k\ge3$ at least $k-2$ of the added lines have
their original partner line present, by the two chiralities.
In each such line subtract **both** original rows in the
Pfaffian. On the centered covariance this factors out $w^2$
per repeated line. Remaining entries are bounded by $C/w$.
For odd $k$ every matching must use at least one same-chirality
entry, bounded by $C y/w^2$. Indeed the numbers of slots of
the two types differ when $k$ is odd. Therefore after multiplying
by $\pi\le C w^2$ each nonempty even contribution is bounded
by $C w^{2+2(k-2)_+-k}$, and each odd one by
$C y w^{1+2(k-2)_+-k}$. Both exponents are nonnegative for
their indicated parities. This proves the corresponding bounds
on the full enlarged $E,O$. It also verifies that the violation
is compatible with the same-order inputs for **all** occupations
of the eight-coordinate output.

[Example](Example.lean) checks the six-slot expansion and a
special scaling. [Fibre](Fibre.lean) checks the full fixed-weight
identities and bounds through (1). [Exact checks](check_exact.py)
form the Pfaffians directly for both rosters, including the
uniform Gram determinants and the two low restrictions.

The residual obstruction in [Filtered (8)](filtered.md) is
therefore genuine at the level of these inputs. Further control
would have to use additional information on the same physical
history. A product of the one-endpoint bounds does not supply it.
