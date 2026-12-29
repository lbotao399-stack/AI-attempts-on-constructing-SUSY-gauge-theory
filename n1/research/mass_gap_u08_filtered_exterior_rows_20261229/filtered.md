# Two independently resolved endpoints

Keep [Columns](columns.md), in particular (2)–(5).
Fix any two rows $f,g$ of norm at most $R$ on the same draw.
Put $f_c=fE_c$, $g_d=gE_d$ for whole singular heights, with
$d$ here a height index. Denote by $Y_{cd}$ the unscaled
centered coefficient vector in order $f_c,g_d$, then any
output sublist of $B$. Use the actual Pfaffian signs **before**
taking the norm. The same height may occur at both endpoints.
Write $P$ for a contraction on the exterior output with
$$
                         \|P\xi\|\le O .                            \tag{1}
$$
Two choices are the projection to retained charge two modulo four
and the orthogonal projection off the uncut vector $\xi$.
The first uses the charge of the **remaining slots**, excluding
the two displayed endpoints. The second subtracts a specified
component on each history. It is a diagnostic and makes no change
to the definition of a physical observable.

The pointwise estimate is
$$
       \boxed{\displaystyle
       m\sum_{c,d}\|P Y_{cd}\|\le (3D_0+1)R^2 O.}                  \tag{2}
$$
With the orthogonal projection the coefficient $3D_0+1$ may be
replaced by $2D_0$. Each norm may also be followed by a bounded
test on its output image. Neither an independent mask on every
matching nor a bound on every charge-zero spectator is implicit.

## 1. The relative creation operator

Let $c(u)$ be exterior multiplication by $u$ and $a_i=c(e_i)^*$.
With $u_c=-C_* f_c^T$, $v_d=C_*g_d^T$ and
$b_{cd}=f_c K J g_d^T$, expansion on the two new rows gives
$$
       Y_{cd}=b_{cd}\xi+c(u_c)c(v_d)\xi.                           \tag{3}
$$
For two remaining slots the two crossed terms have signs minus
and plus respectively. Moving the two new rows to different
prescribed positions amounts to the original exterior ordering.
By charge conversion of whole heights, $b_{cd}=0$ for $c\ne d$.
The direct sum of absolute values is at most $R^2/m$ by
$\|K\|\le1/m$ and Cauchy–Schwarz over the lengths.
[Direct](Direct.lean) handles this sum.

Use a unitary skew basis $M=U\Delta U^T$ of the **retained**
matrix with $\Delta_{i,p(i)}=t_i$ real, $p$ a fixed-point-free
involution and $t_{p(i)}=-t_i$. This auxiliary basis is unrelated
to the fine spectral cells. One finite proof takes the antilinear
operator $S v=M\bar v$. Since $M$ is skew,
$S^2=-M M^\dagger$ and $\langle v,Sv\rangle=0$.
On an eigenspace of $M M^\dagger$ with positive eigenvalue
$\sigma^2$, $S/\sigma$ is antiunitary there and squares to $-1$.
Take a unit vector and its partner, then repeat in their invariant
orthogonal complement. Pair the remaining kernel arbitrarily,
which is possible in even total dimension. Transform the exterior
algebra unitarily as well. Below, $u_i,v_i$ in this basis mean
coordinates after $U^\dagger$.

In this basis write $c_i=c(e_i)$ and put
$$
   d_i=a_i-t_i c_{p(i)},\qquad
   d_i^*=c_i-t_i a_{p(i)},\qquad w_i=(1+t_i^2)^{-1}.
$$
The vacuum equation $d_i\xi=0$ follows by contracting the
exponential as in Columns. The canonical anticommutators give
$$
 \{d_i,d_j^*\}=(1+t_i^2)\delta_{ij},\qquad
 \{d_i,c_j\}=\delta_{ij},\qquad
                  c_i=w_i(d_i^*+t_i d_{p(i)}).
$$
Define $A_u=\sum_i u_i w_i d_i^*$ and
$\alpha(u,v)=\sum_i t_i w_i u_i v_{p(i)}$.
Then
$$
 \begin{aligned}
 A_u^*\xi&=0,\qquad A_u\xi=c(u)\xi,\qquad
 \{A_u^*,A_u\}=\left(\sum_i w_i |u_i|^2\right) I,\\
 c(u)c(v)\xi&= A_u c(v)\xi+\alpha(u,v)\xi.                         \tag{4}
 \end{aligned}
$$
The last term can be large. It must be retained until the
charge test is made. [Fermions](Fermions.lean),
[Superposition](Superposition.lean) and [Expansion](Expansion.lean)
derive these formulas from the indicated creation, annihilation
and vacuum equations, including at $t_i=0$.

For any $z$, the sum $\|A_u z\|^2+\|A_u^*z\|^2$ equals
$(\sum_i w_i|u_i|^2)\|z\|^2$. Taking $z=\xi$ first shows
$$
  A_u c(v)\xi\perp\xi,\qquad
  N_*\|A_uc(v)\xi\|\le\|c(u)\xi\|\cdot\|c(v)\xi\| .                \tag{5}
$$
This is the part of (4) for which a product of one-endpoint
bounds is valid. By [Columns (5)](columns.md), summing the
right side over the two independent endpoints gives at most
$2D_0 R^2 N_* O/m$. Thus (5) pays $2D_0$ in (2) after cancellation
of $N_*>0$. See [Creation](Creation.lean) and [Pair](Pair.lean).

## 2. The cost of the parallel component

The two remaining scalar terms in (3)–(4) both multiply $\xi$.
For each canonical direction let $l_i$ be row $i$ of $U^\dagger$
and $r_i=l_i C_*$. By (2) of Columns and the skew basis,
$$
       m\|r_i\|^2=\operatorname{Re}(l_i H l_i^\dagger)
              \le \|l_i H\|=\|l_i M\|=|t_i| .                     \tag{6}
$$
This uses the same fine charge matrix at both ends of (2) there.
It is an identity on one draw with no assertion about singular
values of a conditional mean.

For the actual $u_c$,
$\sum_c |(U^\dagger u_c)_i|=\sum_c |r_i f_c^T|\le R\|r_i\|$.
Use the lengths and Bessel on the orthogonal fine height
directions. The same holds for $v_d$ with the partner row.
Consequently
$$
  m\sum_{c,d}|\alpha(u_c,v_d)|
    \le R^2 \sum_i \frac{|t_i|}{1+t_i^2}
             m\|r_i\|\|r_{p(i)}\|
    \le R^2\sum_i \frac{t_i^2}{1+t_i^2}\le D_0 R^2.               \tag{7}
$$
[Scalar](Scalar.lean) proves the row and double-sum estimates.
[Parallel](Parallel.lean) applies them to the canonical coefficient.
Pay $O$ for (1) on the combined parallel terms, including the
diagonal $b_{cd}$. Adding the bound of §1 proves (2).
When $P\xi=0$ the parallel part disappears identically.
[Measured](Measured.lean) combines the two calculations.

In particular, without **any** projection one has the exact
reduction
$$
 \left|\sum_{c,d}\|Y_{cd}\|-
       N_*\sum_{c,d}|b_{cd}+\alpha(u_c,v_d)|\right|
             \le 2D_0 R^2 O/m.                                     \tag{8}
$$
The left difference before the outer absolute value is nonnegative
by (5). The omitted scalar is intrinsic,
$b_{cd}+\alpha(u_c,v_d)=\langle\xi,Y_{cd}\rangle/N_*^2$,
with the inner product linear in its second variable.
Thus (8) also defines it measurably on histories without any
measurable choice of $U$. At the level of the full unprojected
two-endpoint norm, exactly this signed sum of two scalar terms
is left by the estimate. [The example](example.md) tests the
necessity of retaining it. The physical normalization and
contact factors are in [Transfer](transfer.md).
