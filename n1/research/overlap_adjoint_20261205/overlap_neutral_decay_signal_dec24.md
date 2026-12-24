# A two-sided length law for a nonzero four-gluino interaction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, C17 and B08.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the dual bound (1)–(5)](overlap_neutral_decay_dual_dec24.md)
at **afb7e838291cc5cc70946acb0ad83828be2e9c4e**,
and [target (1)–(3)](overlap_neutral_decay_target_dec24.md)
at zero mass. Use the actual logarithm in the original
$\chi_b$ coordinates. For every retained cell $x$ there
are constants $c,C>0$ and an integer $l$ independent
of $b,\beta,N,x$ such that
$$
 \boxed{\displaystyle
  c b\ \le\
     \beta\sum_{\substack{J\ \mathrm{four\text{-}slot\ subsets}\\
          \mathrm{at\ least\ two\ slots\ at\ }x\\
          \mathrm{all\ cells\ within\ }l\mathrm{\ of\ }x}}
             E|W_J|\ \le\ C b .}                                   \tag{1}
$$
Each subset is used once in its inherited order.
This quantifies growth with straight segment length
in the weak coupling regime. At the covered widths
the interaction still tends to zero. Its range here
is bounded in coarse lattice units.

## 1. A zero straight-sum variation

Work first at identity, in the original fine gauge
coordinates. Fix the Lie axis of
[first signal (2)](overlap_hard_correlations_signal_dec24.md),
blob **d44abe17335c5c350453969cc3e91a8b23b9cb88**.
The corresponding differential $R$ of adjoint transport
has $R^*=-R$, $\|R\|=2$. Put unit speed on all fine
edges of direction 1 **except** those on straight
coarse segments, and zero on every other edge.
The variation is cell periodic. In each cell exactly
$b$ of the $b^4$ edges in direction 1 have zero speed.
All coarse straight products are fixed to first order.

Use Bloch momentum $p$ on the coarse lattice and first
read the continuous symbol at $p=0$. At this value $Q_b^T$
embeds the constant subspace with entries $b^{-2}$.
For the shift $T_1$ of the November Wilson kernel and
the dot denoting this variation,
$$
 \begin{aligned}
 Q_b\dot T_1 Q_b^T&=(1-b^{-3})R,&
 Q_b\dot T_1^* Q_b^T&=-(1-b^{-3})R,\\
 Q_b\dot D Q_b^T&=(1-b^{-3})\gamma_1 R/2,&
 \dot A_{\rm f}(0)&=\frac{1+t_b}{2t_b}(1-b^{-3})\gamma_1 R .
 \end{aligned}                                                       \tag{2}
$$
The first line counts the moved edges. On constants
$H=-\gamma$ and the compressed derivative of $H$ is
$(1-b^{-3})\gamma\gamma_1 R$ by the Wilson difference
and Laplacian. This anticommutes with $-\gamma$, so the
sign divided difference is one between the two eigenvalues
as in first signal (2). This gives the derivative of
$D$ with its factor $1/2$. Since $D$ and $D^*$ vanish
on constants,
$L_b^{-1}Q_b^T=t_b^{-1}Q_b^T$ and
$Q_b L_b^{-1}=t_b^{-1}Q_b$ at this value.
All variations of $Q_b$ in the derivative cancel by
$\partial(Q_bQ_b^T)=0$ and
$Q_b\partial(Q_b^T Q_b)Q_b^T=0$. The second line follows.

This read at zero is only used to bound the actual
thermal symbol at $p_*=(0,0,0,\pi b/N)$.
Use a cell of $b^4$ sites and keep the phases on
boundary hops. Then $Q_b,\dot Q_b$ have no boundary
phase. The Wilson matrix and its derivative change
by at most $C|p_*|$ in operator norm from zero, since
only a bounded number of stencils meet each site.
The same holds for $D,\dot D$ by the fixed contours,
using the free gap also at zero. At $p_*$ the inverse
of $L_b$ has norm at most $Cb$ by scale (2).
Since $b |p_*|\to0$, the inverse at zero exists with
the same bound and their difference costs $C b^2|p_*|$.
We have $\|\dot Q_b\|\le C b$ by path length and
$\|\dot L_b\|\le C$ by the factor $t_b$.
Differencing the three terms in the derivative of
$A_{\rm f}$ gives
$$
        \|\dot A_{\rm f}(p_*)-\dot A_{\rm f}(0)\|
               \le C b^2|p_*|,\qquad
                   \|\dot A_{\rm f}(p_*)\|\ge c b.                  \tag{3}
$$
Indeed $(1+t_b)/t_b=(b+1)/2$ in (2).
No thermal zero momentum is assumed.

## 2. Localizing the variation without a large boundary cost

For a general fine variation of maximum speed at most
$C_0$ supported on links based in cell $z$, the ordinary
derivative between cells obeys
$$
         \|(\partial_v A_{\rm f})_{yx}\|\le
           C C_0 b\, e^{-c[d_b(y,z)+d_b(z,x)]}.                    \tag{4}
$$
The $Q_b$ derivative has norm at most $C C_0 b$ in
its own cell. The Wilson contour insertion has block
norm at most $C C_0$ times the fixed exponential via
$z$, by bounded incidence. Combine these estimates
with the scale inverse $Cb$ per leg and $t_b\le3/b$.
The proof does not require zero straight sums for the
individual cell restrictions.

By signed translation, the norm in (3) is bounded by
the sum of the block norms over $y$ at fixed input
$x$, using the phases of modulus one. By (4), summing
over $z$ as well, the part at $d_b(y,x)>l$ costs
at most $C b e^{-c'l}$. Fix $l$ to retain at least
half the lower bound. Truncating the original speeds
at a sharp cell boundary would add a large curl there.
Instead choose a fine scalar potential equal to the
first-coordinate displacement from $b x$ in the ball
of radius $4b(L+2)$, and zero outside twice this radius.
Use a piecewise linear radial cutoff multiplying that
displacement, in the lifted fine graph ball. Its gradient
has norm bounded by an absolute constant, uniformly
for the fixed integer $L>l$ to be chosen. The ball
embeds for sufficiently large cutoff.

Take that fine gradient in the chosen Lie axis. On each
straight coarse segment subtract its own mean on every
edge of that segment. The segments have disjoint edge
sets. The resulting variation $v$ agrees with the one
in §1 on cells within $L$ of $x$. It has zero straight
sums and bounded speeds everywhere. Only the subtracted
terms contribute to the curl. The number of segments
touched is at most $C(L+2)^4$ and each has $b$ edges.
By the four-edge and six-face incidence bound,
$$
                        E^2\le C(L+2)^4 b .
$$
By (4) the change in the sum of block norms at the
chosen $y$ costs at most $C b e^{-c'L}$, with $C$
independent of $L$. Choose $L$ fixed so as to retain
a positive multiple of $b$ once more.

Pass to hard coordinates by a gradient with zero
root potentials as in dual §1. By the dual norm lower
bound on this particular vector, and Cauchy–Schwarz
over the bounded number of blocks and entries, we have
$$
 \sum_{\substack{y\\d_b(y,x)\le l\ \mathrm{cells}}}
 \operatorname{Tr}\!\left[
   (\partial_i A_{\rm f})_{yx}^\dagger
        (K^0_{\rm f})_{\rm inv}^{ij}(\partial_j A_{\rm f})_{yx}
                    \right]\ge c b .                               \tag{5}
$$
Indeed the squared sum of the norms is at least $c b^2$
and the squared curl costs at most $C_L b$.
Each individual entry has the upper bound of dual (5).

## 3. Reading the uncontracted quartic

At identity use the real positive covariance
$(K^0_{\rm f})_{\rm inv}^{ij}$ on the hard coordinates
and let $Z$ denote the centered random **linear**
variation of $A_{\rm f}$ with this covariance of
its arguments. Only its second moments enter.
Then $Z^T C'=C' Z$ and $Z^\dagger=\gamma Z\gamma$.
At every cell $y$ one has identically
$\operatorname{Tr}(\gamma Z_{yy})=0$.
In fact each individual link variation at identity
has one traceless adjoint generator, with all unmarked
factors scalar in color. The same holds for the
linear combination in hard coordinates.

In the reading $\chi_b=\sqrt{s_b}\psi$ from
[axial §2](overlap_neutral_decay_axial_dec24.md),
the deterministic leading quartic for $\beta F_4$ is
$$
                   \tfrac18\,\mathbb E(\psi^T C' Z\psi)^2 ,
$$
by the three signed covariances and [flat (3)](overlap_neutral_decay_flat_dec24.md).
Here $\mathbb E$ averages the linear variation only.
Restrict the two odd derivatives in $\mathcal T$ to
the cell $y$ and read the two remaining slots at $x$.
The trace term vanishes at this particular $y$.
Exactly the product rule of axial §2 gives the quadratic
$$
          -\psi_x^T C'\gamma\,\mathbb E[Z_{yx}^\dagger Z_{yx}]
                                                 \psi_x .          \tag{6}
$$
The factor $C'\gamma$ acts at $x$. This follows also
by inserting the projection onto $y$ between the two
$Z$ factors in $C' Z\gamma Z$. Each matrix of the
quadratic in (6) is skew. The trace of the positive
matrix summed over the $y$ in (5) is at least $cb$.
Its Hilbert–Schmidt norm is therefore at least
$cb/\sqrt{12}$. The unitary $C'\gamma$ preserves this
norm, and the two-slot coefficients are twice the
skew entries. Each four-slot coefficient in the
restricted contraction has at most twelve ordered
choices of the differentiated slots, with factors
of modulus at most one. Thus the sum of the absolute
leading coefficients on the indicated four-slot lists
is at least $c'b$.

Their sum is at most $C_l b$ by dual (5) and
Cauchy–Schwarz for each pair covariance. For each
list the error in $L^1$ of the actual scaled coefficient
in the anchored frame is bounded by
$C b^{112}\beta^{-\kappa/4}$ by flat (3).
The number of lists here is bounded independently of
$b$. Orthogonal color rotations preserve the subspace
of exterior coefficients with a given occupation per
cell. The absolute sums before and after rotation
are equivalent with constants depending only on this
fixed ball. Finally $\chi_b=\sqrt{s_b}\psi$ contributes
$s_b^{-2}$ on return to $W_J$, with $1/2<s_b\le2/3$.
This proves (1) without restricting the index or fixing
a single gauge fiber.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
