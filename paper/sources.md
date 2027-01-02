# The finite gluino integral, including zero modes

[Regulator](regulator.md) · [Index](index-four.md) · [Lean target](../formal/overlay/Paper/Target.lean) · [Step 3](../formal/overlay/Paper/Step03.lean) · [Step 4](../formal/overlay/Paper/Step04.lean)

There is **one division after gauge integration** in `expectation`.
The source coefficients exist even at a gauge field where the vacuum
coefficient is zero. Two other constants enter when comparing the code
with the usual Pfaffian. Both are independent of the gauge field.

## Which coefficient the code extracts

There are $2k=12N^4$ Grassmann generators $\lambda$, one per site, spin
component and color. Fix the order used by `berezin`, which takes the
coefficient of their ordered product. For a matrix $M$ the action is
$+\lambda^T M\lambda/2$. Only the skew part $(M-M^T)/2$ contributes.
In the $j$-th exponential term there are $2j$ generators. Terms with a
repeated generator vanish, and only $j=k$ can give the top coefficient.

[`pairs`](../formal/overlay/Paper/Symmetry.lean) lists the two spin
pairs $(0,1)$ and **$(3,2)$** for each site and color. In that order
$C$ has block $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$
on every pair. Let $\varepsilon$ be the sign of that ordered list relative
to `berezin`. Permuting whole pairs costs four transpositions and preserves
the sign. With $e$ the pair listing and $\pi$ permuting its $2k$ slots,

$$
\begin{aligned}
\operatorname{berezin}\!\left(e^{\lambda^T M\lambda/2}\right)
&=\frac{\varepsilon}{2^k k!}
\sum_{\substack{\pi\in S_{2k}\\\text{slot permutations}}}
 \operatorname{sgn}(\pi)
 \prod_{\substack{1\le j\le k\\\text{ordered pairs}}}
 M_{e(\pi(2j-1)),e(\pi(2j))}\\
&=\frac{\varepsilon}{2^k k!}\,
 \texttt{pfaffian}\,(e,M).
\end{aligned}
$$

Here $M_{ij}$ are entries of the bilinear form. The
[code](../formal/overlay/Paper/Pfaffian.lean) uses the full signed sum.
At $M=C$ exactly $2^k k!$ permutations survive, since every block can
be exchanged with any other and each pair can be reversed. Each reversal
changes the entry and the permutation sign together. Therefore

$$
\texttt{pfaffian}\,(e,C)=2^k k!,
\qquad \operatorname{berezin}\!\left(e^{\lambda^T C\lambda/2}\right)
=\varepsilon .
$$

The source $J$ in [`gluinoIntegral`](../formal/overlay/Paper/Positivity.lean)
couples to pairs. For the massive overlap $D_m=m+(1-m)D$ the comparison
at every gauge field is

$$
\operatorname{berezin}\!\left(
 e^{\lambda^T CD_m\lambda/2}e^{\lambda^T J\lambda/2}\right)
=\varepsilon\,
\frac{\texttt{pfaffian}\,(e,CD_m+J)}{\texttt{pfaffian}\,(e,C)} .
$$

Even elements commute, so this follows by multiplying finite exponential
series. The only denominator here is a fixed nonzero number. For the
Wilson weight and the cut in `latticeIntegral`, the same factor
$\varepsilon$ relates its vacuum integral to `functional` at $m=0$,
$J=0$, $F=1$. It cancels from every normalized expectation.

[How large can a coefficient be?](large-fields.md#one-word-at-a-fixed-gauge-field)
The absolute value of each unnormalized ordered word is at most one for
$|m|\le1$. [A quantitative lower bound](large-fields.md) for the
massless partition function uses all the free momenta and a common
interpolation of the links.

## Why the denominator is nonzero

The spin convention of [`Symmetry.lean`](../formal/overlay/Paper/Symmetry.lean)
has $C=\operatorname{diag}(J,-J)$ and
$\texttt{realForm}=\operatorname{diag}(J,J)$, with $J$ here the two-by-two
spin block above. Direct multiplication gives $C^T=-C$, $C^2=-1$,
$\gamma_i^TC=-C\gamma_i$ and $\gamma_5^TC=C\gamma_5$.
The adjoint shifts are real and their transposes are their inverses.
For the mass $-1$ Wilson operator $D_W-1$, transposition reverses the
difference of shifts and fixes their sum. Hence

$$
(D_W-1)^T C=C(D_W-1),\qquad
H_W^T C=C\gamma_5 H_W\gamma_5,\qquad
D_m^TC=CD_m .
$$

The last equality follows by applying the sign function to the middle
one, using spectral interpolation on the finite spectrum, then inserting
$D=(1+\gamma_5\operatorname{sign}H_W)/2$. Thus $CD_m$ is skew.
The spin matrix `realForm` intertwines each conjugated gamma matrix
with the original one, commutes with $C$, and is real orthogonal.
Conjugating $CD_m$ therefore gives its congruence by `realForm`,
applied at every site and color. The same holds for $C$.
A congruence $M\mapsto R^T M R$ multiplies the top coefficient by
$\det R$ by multilinearity and alternation. The two determinants cancel
in the ratio, so the zero-source ratio is real.

For a skew matrix the square of its ordinary Pfaffian is its determinant.
Indeed, bring any nonzero entry to slots one and two by a permutation.
Write the resulting matrix in blocks with invertible two-by-two skew
block $A$ and upper-right block $B$. The determinant-one substitution
with diagonal blocks one and upper-right block $-A^{-1}B$ kills both
off-diagonal blocks. The exponential now factors, and the first block's
top coefficient squared equals $\det A$. Induction ends in the empty
matrix, of Pfaffian one, or in a positive-size zero matrix, of Pfaffian
zero. The permutation sign disappeared on squaring. This proves

$$
\left(\frac{\texttt{pfaffian}\,(e,CD_m)}
 {\texttt{pfaffian}\,(e,C)}\right)^2=\det D_m .
$$

The operator $2D-1=\gamma_5\operatorname{sign}H_W$ is unitary on each
regular background. Expanding $(2D-1)^\dagger(2D-1)=1$ gives
$D^\dagger+D=2D^\dagger D$, hence $\|Dv\|\le\|v\|$. For every real mass,

$$
\begin{aligned}
D_m^\dagger D_m
&=m^2 1+m(1-m)(D^\dagger+D)+(1-m)^2D^\dagger D\\
&=m^2 1+(1-m^2)D^\dagger D,\\
\min(m^2,1)\|v\|^2&\le\|D_mv\|^2\le\max(m^2,1)\|v\|^2.
\end{aligned}
$$

In particular the lower bound above $m=1$ is $\|v\|^2$.
[Step 3](../formal/overlay/Paper/Step03.lean) uses only $0<m\le1$.
[The extension](../formal/overlay/Paper/Mass.lean) uses both sides of one.

For each admissible field the real ratio is continuous in $m$, nonzero
for positive $m$ and one at $m=1$. It is positive there and nonnegative
at $m=0$. This path fixes the sign without connecting distinct gauge sectors.

The [free symbol](november.md#gap-locality-and-the-free-pole) has no zero
on the antiperiodic momentum grid. The zero-mass ratio at the trivial
field is therefore positive. The weight is positive there by
`IsCutoff.one`. Continuity on the [gapped Wilson domain](regulator.md)
gives positivity on a nonempty open set. Its product Haar measure is
positive because finitely many translates cover the compact group.
Consequently the integrated ratio is strictly positive, and the original
Berezin denominator is nonzero for either orientation.

[The ordered minor formula](../formal/overlay/Paper/Berezin.lean)
and [the pair source identity](../formal/overlay/Paper/Physical.lean)
relate the two finite integrals. [Integrability and normalization](../formal/overlay/Paper/Observables.lean)
then give `expectation_one` for the target functional.

## Ordered insertions at a zero

In the `berezin` order insert the monomial with distinct ordered labels
$I=(i_1,\ldots,i_r)$ on the right of the Gaussian. Write $I^c$ for the
remaining slots in increasing order. Only terms that fill exactly these
slots survive. For skew $M$ and even $r$,

$$
\operatorname{berezin}\!\left(e^{\lambda^TM\lambda/2}
 \lambda^{i_1}\cdots\lambda^{i_r}\right)
 =\operatorname{sgn}(I^c,I)\operatorname{Pf}(M|_{I^c}) .
$$

The sign is that of the concatenated list. Odd $r$ and repeated labels
give zero. In particular the fully saturated ordered insertion is one
even for $M=0$. In a basis adapted to $\ker M$, omitting any kernel
generator gives zero. No inverse of $M$ enters the coefficient.

These are finite polynomials in matrix entries. On the closed admissible
set all entries of $D$ are continuous and bounded. The plaquette factors
in `latticeField` are continuous on a compact group. At fixed $N$ every
ordered product of lattice fields thus has a finite integral, including
all coincident insertions. This bound does not control a sequence of
increasing volumes.

## Axial rotation

The gauge transformation of the fine links acts at the odd sites by
the real adjoint matrix $R$ of the site transformation, repeated on spin.
The intermediate transformations cancel in a two-link product.
Consequently $D\mapsto R D R^T$ and $R^T C R=C$.
Since $\det R=1$, changing the gluino variables changes the pair source
to $R^T J R$ and the scalar insertion to its gauge translate, with no
Jacobian. The class function and product Haar measure are unchanged.

For the axial rotation, [`chiralGenerator`](../formal/overlay/Paper/Chiral.lean)
is $\gamma_5(1-D)$ and its trace is $\nu$. The infinitesimal change of
the massless skew form is

$$
\begin{aligned}
[\gamma_5(1-D)]^T CD+CD\gamma_5(1-D)
 &= C[(1-D)\gamma_5D+D\gamma_5(1-D)]\\
 &= C[\gamma_5D+D\gamma_5-2D\gamma_5D]=0 .
\end{aligned}
$$

For $R=\exp(\mathrm i\alpha\gamma_5(1-D))$ it follows that
$R^T CD R=CD$ and $\det R=e^{\mathrm i\alpha\nu}$. Thus at fixed field

$$
\operatorname{berezin}\!\left(e^{\lambda^T CD\lambda/2}F(R\lambda)\right)
=e^{\mathrm i\alpha\nu}
\operatorname{berezin}\!\left(e^{\lambda^T CD\lambda/2}F(\lambda)\right).
$$

This is the **positive** exponent in `step04`. The transformed integration
measure $d(R\lambda)=(\det R)^{-1}d\lambda$ has the negative exponent
in the article. For an ordered product, differentiating and dividing by
$\mathrm i$ replaces each factor in turn by its variation, in place.
For a site-dependent infinitesimal matrix $A$, substitution by $1+tA$
also changes the action. At first order,

$$
\begin{aligned}
&\operatorname{berezin}\!\left(e^{\lambda^T CD\lambda/2}
  \sum_{\substack{1\le j\le r\\\text{insertion positions}}}
 \lambda^{i_1}\cdots(A\lambda)^{i_j}\cdots\lambda^{i_r}\right)\\
&=\operatorname{berezin}\!\left(e^{\lambda^T CD\lambda/2}
 \left[\operatorname{Tr} A-\tfrac12\lambda^T(A^T CD+CD A)\lambda\right]
 \lambda^{i_1}\cdots\lambda^{i_r}\right).
\end{aligned}
$$

For $A$ equal to the projection onto a site times $\gamma_5(1-D)$, the
left side contains only insertions at that site. These are the finite
contact terms. Summing over the sites removes the action variation.
The [index proof](index-four.md) gives $e^{\mathrm i\pi\nu/2}=1$ under
its stated cap. The uniform Wilson gap by itself does not imply this.

## What the block variable measures

[`Block.kernel`](../formal/overlay/Paper/Block.lean) acts on the ordered
pair $(\sigma,\lambda)$. Its Gaussian exponent is

$$
\tfrac12\lambda^T CD\lambda
-\tfrac12(\sigma-\lambda)^T C(\sigma-\lambda).
$$

Thus `original` in [`Theory.lean`](../formal/overlay/Paper/Theory.lean)
inserts observables of $\sigma$. The shear to $(\sigma-\lambda,\lambda)$
has determinant one. For an external odd column $\eta$ anticommuting with
both fields, let $Z_0(\eta;U)$ be the original unnormalized integral with
linear source $\eta^T\lambda$. Integration of the first variable gives
the doubled source integral

$$
\left(\text{fixed orientation factor}\right)
 \exp\!\left(-\tfrac12\eta^T C^{-1}\eta\right)Z_0(\eta;U).
$$

To check the sign, write $y=\sigma-\lambda$. Completing the square gives

$$
-\tfrac12 y^T C y+\eta^T y
=-\tfrac12(y+C^{-1}\eta)^T C(y+C^{-1}\eta)
-\tfrac12\eta^T C^{-1}\eta .
$$

Translation by an external odd constant leaves the top coefficient in $y$
unchanged. The omitted constant is the top coefficient for $-C$ times the
sign comparing the doubled order with the two separate orders. It is
nonzero. The contact multiplier is $\exp(\eta^T C\eta/2)$ since
$C^{-1}=-C$. Its inverse is obtained by negating the exponent. This
recovers **all** original coefficients by polynomial multiplication,
including coincident ones. For two insertions the added contraction of
$y^i y^j$ is $(C^{-1})^{ij}$ times the vacuum coefficient. In the
displayed basis this is the entry in row $i$, column $j$ of $-C$
times that coefficient. It vanishes at distinct sites.

The doubled generator acts by
$\delta\sigma=\gamma_5\sigma$ and
$\delta\lambda=\gamma_5(\sigma-D\lambda)$.
In variables $(\lambda,y)$ it is

$$
\begin{pmatrix}
\gamma_5(1-D)&\gamma_5\\
\gamma_5D&0
\end{pmatrix}.
$$

For the diagonal skew form with blocks $CD,-C$, the top-left variation
vanishes by the chiral relation, the upper-right variation is
$-(\gamma_5 D)^T C+CD\gamma_5=0$, and the other two blocks vanish by
skewness and the zero diagonal block. The trace is still $\nu$.
Consequently the source polynomial including its contact factor transforms
under the on-site rotation by $e^{\mathrm i\alpha\nu}$.
A coefficient with $k_+$ positive and $k_-$ negative chirality sources can
survive only if $k_+-k_-=\nu$. After gauge integration the condition is
$k_+-k_-=0\bmod4$ on the index domain. This recovers the
[on-site calculation](../n1/research/overlap_adjoint_20261205/onsite_axial_sources.md)
with the draft's $C$.

The [occupied-vector calculation](fock.md) derives the same insertion
rule using the Wilson spectral projection. For the different noise in
Step 7, [compare the two contact signs](quadratic.md#which-field-is-inserted).

## Which bilinear is odd?

The preceding calculation uses the doubled field. Write $B_\pm$ for
the **unshifted** local bilinear $\lambda^T C P_\pm\lambda$, with
$P_\pm=(1\pm\gamma_5)/2$. On each chiral spin pair of each color the
upper off-diagonal entry of $C$ is $c=1$ or $-1$. In its original spin
order the auxiliary weight is $1-c y^1y^2$. Dividing the top coefficient
by the one for this weight gives

$$
\langle y^1\rangle_y=\langle y^2\rangle_y=0,\qquad
\langle y^1 y^2\rangle_y=-1/c,\qquad
\langle 2c(\lambda^1+y^1)(\lambda^2+y^2)\rangle_y
=2c\lambda^1\lambda^2-2 .
$$

Here only $y$ is integrated. There are three colors, so

$$
\begin{aligned}
B_\pm(\mathrm i^{\gamma_5}\sigma)&=-B_\pm(\sigma),\\
\langle B_\pm(\sigma)\rangle_y&=B_\pm(\lambda)-6,\\
B_\pm(\mathrm i^{\gamma_5}\lambda)-6&=-B_\pm(\lambda)-6
\ne -(B_\pm(\lambda)-6).
\end{aligned}
$$

The first line and invariance of the doubled integral imply a zero
one-point function for the second line. A linear substitution of the
physical generators always fixes the constant term. See
[`quarter_bilinear` and `fiber_bilinear`](../formal/overlay/Paper/Bilinear.lean).

This argument does not invert $D$. Even when $D$ has a kernel, the gap
of $H$ gives the spectral projection $P_{>0}(H)$ and
$D=(1-\gamma_5)/2+\gamma_5 P_{>0}(H)$. Insert **this $D$** into the
polynomial doubled integral above. Replacing $D^{-1}-1$ by the projection
inside a normalized propagator has no such justification.

### Products at distinct sites

[From one site to the full smeared correlation](ordered.md) gives the
proof in Lean and a table of the allowed indices.

At fixed $\lambda,U$, the auxiliary Gaussian is a product over sites,
each with a nonzero top coefficient and an even number of variables.
For an ordered list with one factor per site, integrate the auxiliary
variables one site at a time. Only terms filling that site's entire
auxiliary degree survive. Moving these twelve generators past any
other factors gives sign $+1$. The $\lambda$ factors retain their order.
Hence every bilinear of $\sigma$ is replaced by the shifted bilinear and
every $F_{\rho\sigma}\sigma_\alpha$ by $F_{\rho\sigma}\lambda_\alpha$,
with **no cross contractions**. This includes every nonzero summand in
[`latticeCorrelation` with a `TimeOrdered` test](../formal/overlay/Paper/Target.lean):
two coincident sites would have equal Euclidean times.

A raw list with $b$ bilinears and $n_+,n_-$ strengths with upper and
lower spin, respectively, has quarter phase
$(-1)^b\mathrm i^{n_+-n_-}$. On the index domain its integral is zero
unless $2b+n_+-n_-$ is divisible by four. For a renormalized list, expand
each row of $Z$ first. Parity alone need not preserve chirality.
The argument concerns the full finite integral. A symmetry can permute
vacuum sectors, so their individual one-point functions need not vanish.

### A contact at one site

For one chirality write $B=B_\pm(\lambda)$ and let $B_i$ denote its
summand of color $i$. Each $B_i^2=0$. Distinct colors use disjoint
auxiliary pairs. At one site this gives

$$
\begin{aligned}
\langle B_\pm(\sigma)^2\rangle_y
&=(B-6)^2-\sum_{\substack{i=1,2,3\\\text{colors}}}(B_i-2)^2
=(B-6)^2+4B-12,\\
\langle B_\pm(\sigma)^3\rangle_y
&=6(B_1-2)(B_2-2)(B_3-2)
=B^3-6B^2+24B-48 .
\end{aligned}
$$

For example at $D=1$ the normalized physical Gaussian gives the first
three moments of $B$ as $6,24,48$. The averaged cube in the last line
has expectation zero, while $\langle(B-6)^3\rangle=48$.
This is an algebraic check with the reference Gaussian, independent of
whether $D=1$ occurs on a given lattice.
