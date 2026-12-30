# What a complete pair pays for

Work at a fixed draw on the same positive-sea history as
[Conditioning §§1–2](../mass_gap_u07_complete_source_rank_20261229/conditioning.md).
The mass is $0<m<1$. Use the massless fine half-overlap $D$,
$D_m=D+m(1-D)$ and $K=(1-D)D_m^{-1}$. Then

$$
  K+K^\dagger=2m K K^\dagger=2m K^\dagger K,\qquad
  \|DK\|\le1.
$$

These follow by the normal overlap circle, including heights
zero and one. Keep the full fine space.

## 1. Old and new rows

Use $l$ complete chiral pairs of the actual uncut retained
map $B_s=B_{s,N}$. For $I$ a subset, let $U=U_I$ be its
$2|I|$ rows in their original order, with both rows of
each pair. Denote by $p_I=P_m(I)/p_m$ its signed unscaled
complete coefficient in vacuum units. Thus $p_\varnothing=1$
and $p_I\ge0$. In the notation of
[Source](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
the vacuum $p_m$ already occurs in $d\pi_m=p_m\,d\mu/\mathcal Z_m$.
Put

$$
   G=UKU^\dagger,\quad J=G^{-1},\quad A_I=JUK,\quad
   K_I=K-KU^\dagger A_I.                                         \tag{1}
$$

Use (1) only if $p_I>0$. On an empty roster $K_I=K$ and
$A_I$ has no rows. A singular $G$ has $p_I=0$. A left null
vector gives a zero row combination of $UK$ by the positive
mass identity, so every extension with that complete block
has zero Pfaffian. All estimates below that use (1) are
under $p_I$. In the formal `Catalog` take any matrix $J$
of the prescribed size on the null stratum, for instance
zero. Values of the derived matrices there are immaterial.
The letter $J$ here denotes an inverse, independently of
the charge matrix $C^{-1}$.

On the positive stratum all ordered additional centered
arguments have their Pfaffian calculated with $K_I C^{-1}$
and prefactor $p_I$ in vacuum units. This is the block
elimination in Conditioning (3). In particular
$U K_I=0$, $K_I U^\dagger=0$ and
$K_I+K_I^\dagger=2mK_I K_I^\dagger$. The latter also
equals $2mK_I^\dagger K_I$, since $1-2m K_I$ is a
square coisometry. The conditioned covariance can mix
the **original** heights.

## 2. Two signs of the minor

For the two-column coordinate inclusion $V_i$ of a selected
pair $i$, put $d_i=p_{I\setminus\{i\}}$. For an additional
pair of rows $W_j$ put $w_j=p_{I,j}$, with a fresh label
even if the values repeat. The actual determinant identities
are

$$
 \begin{aligned}
  \det G&=p_I^2,\\
  \det(G+z V_i V_i^\dagger)&=(p_I+z d_i)^2,\\
  p_I^2\det(1+z W_j K_I W_j^\dagger)&=(p_I+z w_j)^2.              \tag{2}
 \end{aligned}
$$

For the first two use $C^{-1}U^T=U^\dagger J_I$ where
$J_I$ has blocks $\sigma_i J_2$ with
$J_2=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$
and $\sigma_i$ the chirality. Thus $\det J_I=1$ and
$p_I=(\prod_{i\in I}\sigma_i)\operatorname{Pf}(GJ_I)$.
The perturbation of the skew block adds $z\sigma_i J_2$
in that pair only. The two positions are adjacent, so the
coefficient of $z$ in the signed Pfaffian is exactly $d_i$,
including the deletion of its chirality sign. Squaring
gives the stated determinant without choosing a square-root
branch. For the last identity take the Schur complement on
the old block, giving the signed new pair reading $w_j/p_I$.
Adding the unit in that pair gives the polynomial
$1+z w_j/p_I$ before squaring. This argument allows both
signs $z=\pm1$, even if the perturbed matrix is singular.
It includes nonzero index and all equal-height degeneracies.

For any two-by-two $X$,

$$
     \det(1+X)-\det(1-X)=2\operatorname{tr}X.
$$

Apply the determinant lemma in (2) for a deletion, then
subtract the two signs in each formula. We get
$p_I\operatorname{tr}(V_i^\dagger J V_i)=2d_i$ and
$p_I\operatorname{tr}(W_j K_I W_j^\dagger)=2w_j$.
See [Minor](Minor.lean). Multiply the identity for $K$ by
$JU$ on the left and its adjoint on the right to obtain
$J+J^\dagger=2m A_I A_I^\dagger$. Using the identity
for $K_I$ as well, take real traces and sum over the pairs.
For $W$ the stack of all added rows this gives

$$
 \boxed{\quad
 m p_I\|A_I\|_{\rm HS}^2=2\sum_{i\in I}p_{I\setminus\{i\}},\qquad
 m p_I\|W K_I\|_{\rm HS}^2=2\sum_j p_{I,j}.
 \quad}                                                          \tag{3}
$$

[Mirror](Mirror.lean) and [PairCost](PairCost.lean)
check these identities from the determinant data. The
finite formulation allows any indicated collection of
two-column frames resolving the identity, with (2) at the
two signs. Replacing $K$ by $K^\dagger$ and $J$ by $J^\dagger$
leaves the first squared norm unchanged, since it is
$\operatorname{Re}\operatorname{tr}J/m$. The same assertion
for $WK_I^\dagger$ follows from normality of $K_I$.
This avoids assuming $G$ normal or uniformly invertible.

## 3. Summing over occupations

Let $b$ be even or odd and $\bar b$ the other parity. Use
$F_b=\sum_{|I|\in b}p_I$, $F=F_{\rm even}+F_{\rm odd}$.
If $R\ge\|U_I\|$ for every $I$, define

$$
 \alpha_I=1+\|U_I\|\,\|A_I\|_{\rm HS},\qquad
 m\sum_{|I|\in b}p_I\alpha_I^2
      \le 2m F_b+4R^2 l F_{\bar b}.                              \tag{4}
$$

Indeed $(1+r)^2\le2+2r^2$. Apply (3) for $p_I>0$
and use a nonnegative right side also for $p_I=0$.
The multiplicity follows from the exact identity, for
arbitrary scalar weights $a_i$,

$$
 \sum_{|I|\in b}\sum_{i\in I}a_i p_{I\setminus\{i\}}
   =\sum_{|J'|\in\bar b}\left(\sum_{i\notin J'}a_i\right)p_{J'} .
$$

See [Cost](Cost.lean), [Parity](Parity.lean) and
[Catalog](Catalog.lean). A tagged exceptional set can depend
on the occupied block. For a common bad event $B$, a positive
threshold $t$ and $F_b\le H_0$,
[Law](Law.lean) and [Weighted](Weighted.lean) yield

$$
 \int\sum_{|I|\in b}p_I\,\mathbf1_{B\ \mathrm{or}\ \alpha_I>t}\,d\pi_m
 \le H_0\pi_m(B)+\frac{2}{t^2}\int F_b\,d\pi_m
          +\frac{4R^2 l}{m t^2}\int F_{\bar b}\,d\pi_m .          \tag{5}
$$

One can retain the exact old weight on $B$ in the first
term. This is an estimate on the joint measure of the draw
and its tag. In particular it does not discard a draw for
all tags whenever one tag has a large inverse.
