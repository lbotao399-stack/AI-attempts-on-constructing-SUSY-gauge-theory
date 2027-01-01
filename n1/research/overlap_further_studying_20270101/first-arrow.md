# Normalizing the first physical instanton map without choosing its source by the map

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the selected massless AP hypotheses
of [Descendant products](descendant-products.md) and
[Translation obstruction](translation-obstruction.md), including
the hypotheses of their physical inputs. In §§2–3 also use the
field estimates of [Charge scales §2](charge-scales.md) with the
subpower choice there. Suppose $\xi\ne0$. This is a conditional
determination **as a function of physical readings**. It includes a
denominator estimate that does not require either of the two ordinary
products to be individually nonzero.

## 1. Fixed units

Choose the five physical graded lines $S,X,C=C_4,Y,Z$ independently
with any fixed bases. For example take the orthogonal projection
on separated rows in [Four products §1](four-products.md).
Take the actual mass $S$ in fixed units, with $\xi$ the square
in those units. Define
\[
  X^2=p Z,\qquad SC=u Z,\qquad
  [p_1 y_2-p_2 y_1]=d Z,\quad q_{\rm gr} y_i=p_iY .
\]
In the last equation use just the top and the **chosen** $Y$.
The independent measurement $d$ is nonzero by Translation
obstruction (1). Use $k,l$ of
[Translation square (2)](translation-square.md), which use only
the diagonal physical charge when calculated on the top. Write
$d_1 Y=a X$ for the first drop in these units. Then
\[
          \boxed{\quad a=-\xi\,\frac{d}{l u-k p}\ .\quad}            \tag{1}
\]
All quantities on the right except the separated scalar are
associated graded measurements. In particular none asks for the
lowering entry being determined, a choice of a normalized primitive
of $SX$, or a fit of the associator.

Indeed the *secondary* source has top class $cY$ with $c\ne0$
and $c a=-\xi$ by [Weight four (2)](weight-four.md). Its
translation obstruction is $c d$ by linearity, including when
calculated via the full corrected expression of Translation
square (4). Thus $c d=l u-k p$ by its (5), which proves both
the denominator assertion and (1). This eliminates the unknown
coefficient of the secondary source. The sign includes the
associator sign in that construction.

In particular one can choose $Y$ by **translations** alone,
as the inverse image of $Z$ under (1) of Translation obstruction.
Then the numerator is $-\xi$. The prescription also works for
a line fixed by a specified nonzero projected word of ordinary
fields. To apply it to an odd polynomial normalized in another
description requires its physical line identification.

## 2. A noncancelling combination on the actual thin levels

Write $\sigma_F$ for the scalar by which the moving unit of a
line $F$ maps to the fixed unit under $U_j=M^{-4}I_j$, with
the bounded sections and projections of Translation obstruction.
The movement is on **graded cohomology**. In particular it does
not prescribe the lower admixtures of an input. For each of the
five lines
\[
                  |\sigma_F|=M^{-w_F+o(1)} .                        \tag{2}
\]
The upper bound follows from the section and the top field change.
For the lower bound apply the inverse top field change to a fixed
representative and use the bounded projection. This is valid
on quotient norms since the changes intertwine the two charges
up to a scalar, so kernels and boundary spaces match. Use the
common phases of Descendant products and put
\[
 G_j=\gamma_j/\alpha_j,\qquad R_j=M G_j,\qquad
                |\gamma_j|=M^{-1/2},\quad |\alpha_j|=M^{o(1)} .
\]
We prove the last two-sided estimate below using the descended square.

Use the normalized total differential of Descendant products (2)
and denote the corresponding coefficients by a subscript $j$.
The degree-two generator maps to $R_j^2 t$. On the ordinary
complex the charge is transported with factor $G_j$ and
each translation with $M^{-1}$. Thus exactly
\[
 \begin{aligned}
  \xi_j&=\sigma_S^2\xi,&
  a_j&=G_j\frac{\sigma_Y}{\sigma_X}a,&
  d_j&=\frac{1}{M^2G_j}\frac{\sigma_Y}{\sigma_Z}d,\\
  p_j&=\frac{\sigma_X^2}{\sigma_Z}p,&
  u_j&=\frac{\sigma_S\sigma_C}{\sigma_Z}u,\\
  k_j&=\frac{\sigma_S^2}{R_j^2\sigma_X}k,&
  l_j&=\frac{\sigma_S\sigma_X}{R_j^2\sigma_C}l .
 \end{aligned}                                                       \tag{3}
\]
For $d_j$ one translation on each side of a charge inverse
gives the first factor. For $a_j$ use naturality of the
first drop under filtered invertible changes. Here $a_j$ is
the entry for $d_{\rm thin}/\alpha_j$. For the usual normalized
charge of First multiply it by $\alpha_j$.

Choose moving units $B^m S$ for $m=0,1,2$ in the sense of
Descendant products §2. Choose any fixed limiting list unit
of $Y$ and use its limiting obstruction as the unit of $Z$
in the pair splittings. Then
\[
               k_j\to-1,\qquad l_j\to-3/4,\qquad d_j\to1 .          \tag{4}
\]
These are separately established limits of physical top
measurements. In particular $k_j\to-1$ and (2)–(3) give
$|G_j|=M^{-1/2+o(1)}$, proving the asserted subpower estimate
for $\alpha_j$ without any rate on the list convergence.

Both $p_j$ and $u_j$ tend to zero. Indeed use the ordinary
form-zero comparison in Descendant products §1 at total
dimension fourteen with the full closed lifts of $S,X,C$.
The normalized thin expansion converges on these homogeneous
limit representatives. Its projection to the line of $Z$
has zero limit since both leading products restrict to
zero on the axis and hence are tree boundaries by the
injection through $N=12$. The bounded projection kills those
boundaries in the limit. The estimate (4) there controls
the omission of all higher Taylor orders also on lower
admixtures.

Despite these two zero limits, put $H_j=p_j-3u_j/4$. Then
\[
 \boxed{\quad |H_j|=M^{o(1)},\qquad
  |p_j|+|u_j|\le C|H_j|,\qquad
             a_j=-\frac{\xi_j}{H_j}(1+o(1)).\quad}                 \tag{5}
\]
Here $M^{o(1)}$ includes a lower bound with every fixed
power slack. To prove this, the common multiplier
$T_j=\sigma_S^2\sigma_X/(R_j^2\sigma_Z)$ has modulus
$M^{o(1)}$ since $-6-7-1+14=0$. By (3)
\[
           (l_j u_j,k_j p_j)=T_j(l u,k p).
\]
The difference on the right is nonzero by §1. By (4)
the two entries on the left control $|p_j|+|u_j|$ up to
a fixed constant. Consequently
$H_j/T_j\to l u-kp\ne0$. Substitution of (3) in (1)
proves (5). In particular one is allowed to substitute the
limiting numbers from (4) even in this vanishing difference.
Convergence of the two factors separately would not have
justified that substitution.

## 3. Accuracy needed for the two product readings

Let $p_j^*,u_j^*$ denote the measurements just described:
the top coefficients from the connected radial two-profile
experiment (3) of Descendant products on the moving closed
lifts, followed by the bounded projection to $Z$. This uses
all lower-coordinate subtractions. In particular the fields
are the full lifts through the cut for each input. Its (4)
gives
\[
      |p_j^*-p_j|+|u_j^*-u_j|\le C M^{-1+7/100}.
\]
For this use of (4) one projects **after** the complete
product. One can extract its local coefficients from fixed
separating tests through the assigned output dimension. Their
remainder is covered by the same estimate. No precision
estimate on the limit of a vanishing free product is being
assumed. Thus the quotient in (5) can also use
$H_j^*=p_j^*-3u_j^*/4$ in place of $H_j$. Even an additional
absolute error $O(M^{-\delta})$ for any fixed $\delta>0$
in these moving readings preserves (5). This concerns the
physical continuum readings at fixed interior level. No
such error is claimed for a prescribed bare lattice size.
The factor $\xi_j$ can be obtained from the fixed-window
separated pair in [Bare calibration (4)](bare-calibration.md)
by the first formula of (3).

For the remaining maps one also obtains an alternative rank
test:
\[
    \lim_j\frac{p_j^*}{H_j^*}=
                  \frac{-k p}{l u-k p}.                            \tag{6}
\]
A nonzero limit suffices by Weight four §3. Equivalently the
physical reading $|p_j^*|$ eventually exceeds $M^{-1/2}$
if $p\ne0$ and eventually lies below that threshold if $p=0$,
by (2)–(3). There is no bound here on the onset of that
alternative. Unlike a direct reading of a first lowering,
this test does not require an absolute accuracy smaller
than the scale $M^{-6}$ in the product. The value of (6)
and the microscopic scalar amplitude are still needed.

[Exact checks](test_np_first_arrow.py) independently change
the five line units, the two derivative units together and
the charge phase, and include a vanishing product in each
slot.
