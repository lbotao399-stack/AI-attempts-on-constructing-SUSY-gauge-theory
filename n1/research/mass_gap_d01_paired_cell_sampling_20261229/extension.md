# The cost of a large target rank

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

Use [Setting](setting.md) and the original lists
of [Packets](packets.md). Take the cores of
[Recovery](recovery.md), each of diameter at most
$4h$, and $\rho=h/(64M)$. Ordinary arguments
already added at separate physical sites remain
distinguished from the frame positions.

## 1. A gain for old lists with double visits

Suppose the broad test (3) of Setting holds and
$$
       R\ge R_0=128 J_0(2M+2+\ell).
$$
For any such list domain let $H_j$ be the Hilbert
norm on the old domain with $j$ extra distinguished
pairs of complex site arguments, a plus and a minus
per pair, with the stated separations. Use all
admissible assignments of these extra positions.
The mark stays fixed throughout.
At each step up to $M$ total ordinary arguments,
$$
       \frac{\nu^3D\sqrt R}{32}\, H_j\ \le\ H_{j+1}.                \tag{1}
$$
The argument uses the mechanism of
[Blocks §§3–5](../mass_gap_d01_rank_free_projected_moments_20261229/blocks.md).
We give the changes in full because local
directions may now be trapped on both signs.
In particular the trim need not be orthogonal
to the target.

Fix one old tuple, including the first $j$ extra
pairs, with original scalar value $w$. Delete a ball
of radius $8h$ around one site in each of its
occupied cores, and around each of its extra
positions. Let $\Omega$ be what remains.
There are at most $M$ deletions. On one such
ball $B$, for orthonormal complex columns $l_i$
of the positive plus target,
$$
               \sum_{i=1}^R\|\mathbf1_B l_i\|^2
                               \le 2+\delta R .                    \tag{2}
$$
Indeed the compression to this target also has
second quaternion eigenvalue at most $\delta$.
Only two complex directions can exceed it.
Thus at least $R-M(2+\delta R)\ge R/2$ of the
trace survives. No minimum for individual
columns has been used.

Put $n=\lfloor d/(8h)\rfloor$, $J_0=n^4$, and
use boxes of side $d/n$ with concentric interiors
of half that side. Of the sixteen half-side
shifts choose one retaining at least $R/32$
in the allowed interiors. Use half-open intervals
throughout so that the interiors across shifts
partition the torus. Each box $C$ meeting
the lattice is contained in a ball of radius
$64h$ about one of its sites. For that box
choose the subspace of Setting (3) with the
old deleted balls and this one additional ball.
Call it $V_C^-$. Also choose one common
$V_{\rm old}^-$ for the old deleted balls alone.

## 2. Discarding directions including target components

Write $Z_0$ for the positive mixed form below
$b$ and $Z_H=Z-Z_0$ so $\|Z_H\|_{\rm op}\le H=q/b$.
At this step only, take $U_C$ to be the space
of plus vectors $x$ supported in the allowed
interior of $C$, with
$$
 x^\dagger E_{\{0\},+}=0,\quad
 x^\dagger Z\bar y=0\quad\text{for every old minus argument }y,
 \qquad Z_0^T\bar x\in V_C^-\cap V_{\rm old}^- .                                     \tag{3}
$$
The old $y$ include the actual frame columns
at a double visit. The final condition costs
at most $2\ell$ complex dimensions, since the
image lies in $P_-$ and the constraints on
$\bar x$ are linear in $\bar x$. With the
kernel and old positions the total cost is
at most $2M+2+2\ell$ per box. Each lost
unit direction removes at most one from
the trace. Hence, for $U=\bigoplus_C U_C$,
$$
       W_0=\sum_i\|\Pi_U l_i\|^2
             \ge R/32-J_0(2M+2+2\ell)\ge R/64 .                     \tag{4}
$$

The two subspaces play different roles.
The box-specific one suffices to estimate
the matching block. For the lower bound on
the entire image we need the old-ball
inequality on **sums** of input columns,
which explains the common constraint in (3).

## 3. The separated part of the original matrix

On the conjugate domain $\bar U$ put
$$
       A=\mathbf1_\Omega Z_0^T|_{\bar U},\qquad
       J=\mathbf1_\Omega Z_H^T|_{\bar U}.
$$
Use $|A|_R$, the Euclidean norm of the first
$R$ singular values, padded by zero. By
Blocks §4 this is the supremum of
$\|A X\|_{\rm HS}$ over contractions from
$\mathbb C^R$, invariant under taking the
adjoint. Write $K=|A|_R$.
Before restricting to $\Omega$, testing the
adjoint on the first $R$ target minus columns
gives a squared norm at least $D^2 W_0$.
Indeed the exact positive columns have
$s_i\ge D$ and the adjoint maps the $i$th
minus column to $s_i\Pi_{\bar U}\bar l_i$.
All images lie in $V_{\rm old}^-$ before
restriction. Therefore
$$
                     K\ge\nu D\sqrt R/8 .                           \tag{5}
$$
The proof did not require the removed broad
directions to be intervening ones.

Let $A_{\rm near}$ keep only input and output
in the same outer box. For any contraction $X$
as above put $X_C=\Pi_{\bar U_C}X$.
The box-specific condition gives
$$
   \|A_{\rm near}X\|_{\rm HS}^2
      \le(1-\nu^2)\sum_C\|A X_C\|_{\rm HS}^2
      \le(1-\nu^2)K^2.                                             \tag{6}
$$
For the first inequality, outside the union of
the old balls and the box the image has norm
at least $\nu$ times the norm before restriction
and hence at least $\nu$ times the restricted
norm. For the second, average squared norms
with independent signs on the input boxes.
The signed sum of the $X_C$ is still a
contraction. In particular this estimate
does not use a factor $J_0$ in the width ratio.

Both $J$ and $J_{\rm near}$ have operator norm
at most $H$, the latter by disjoint blocks.
Thus for the far part $\mathcal F$ of the
**original** form on this domain,
$$
 \begin{aligned}
 \|\mathcal F\|_{\rm HS}
  &\ge (1-\sqrt{1-\nu^2})K-2H\sqrt R\\
  &\ge(\nu^3 D/16-2H)\sqrt R
      \ \ge\ \nu^3D\sqrt R/32 ,
 \end{aligned}
$$
since $64H\le\nu^4D$.

## 4. Adding ordinary coordinates

Use any orthonormal basis of $U_C$ and take
the new minus site in $\Omega$ outside $C$.
Expansion at the new plus argument $x$ gives
exactly $\pm w\,x^\dagger Z e_y$ for this
new minus coordinate $e_y$. There is no
kernel term, no old minus incidence, and no
pair with the possible plus mark. All the
old terms and their signs remain together.

The new arguments are at distance at least
$2h$ from one another, by the interior
margin, and at least $\rho$ from every old
visited cell and extra position. Bessel on
the new plus argument in the disjoint
interiors gives a sum of squares over actual
allowed sites bounded **below** by
$|w|^2\|\mathcal F\|_{\rm HS}^2$.
Summing over the old tuples proves (1).
The appended positions are distinguished,
so their use does not multiply the number
of representations of one old list.
The cells, frames and any double visits
from the earlier measurement have not
been replaced during this extension.
