# Decoupling a prescribed overlap line from the marked responses

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap D02 at C14 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December UTC.
Keep [the original signed spin shifts and massless vacuum](overlap_valence_target_dec23.md),
[$L,\ell,A$ and the range of valence masses in slab §1](overlap_valence_slab_dec23.md).
Write
$$
                         d=\beta^{-1/16}\ell^{20}.
$$

## 1. The sparse comparison

For any ternary divisor $b$ of $N/32$ with $b\ge\beta^{3/2}$
use the actual $Q_b$ at one prescribed origin. On this grid
observe any list $W$ of $a$ distinct positive straight products,
$1\le a\le A/2$. Use $dg$ for product probability Haar on that
list. Write $J$ for a product of a fixed number of scalar entries
$$
                u Q_b T Q_b^T v^T,\qquad \|u\|,\|v\|\le1,             \tag{1}
$$
including arbitrary conjugates. Rows on the grid are deterministic
and may vary with cutoff. Each $T$ is a fixed-length product of
$R_m$, $D D_m^{-1}$, their conjugates, transposes or adjoints,
and fixed spin matrices of norm at most one. Different factors
may use different allowed masses. The empty product is allowed.
Then
$$
 \boxed{\displaystyle
    \sup_{|f|\le1}
    \left|\mathbb E_0[J f(W)]-\mathbb E_0[J]\int f\,dg\right|
                       \le C a^{3/2} d .}                            \tag{2}
$$
Tests are complex Borel functions. The constant depends on the
fixed number of factors, their lengths and mass range. There is
no factor of the number of coarse sites. In particular second
moments of the compressed responses are included. A Pfaffian sign
representation for holomorphic products alone would not justify
a joint test with their conjugates.

## 2. A whole fiber of parallel lines

Fix a coordinate axis and a window of $L$ consecutive slices.
Take $p$ distinct transverse positions, $1\le p\le A$. In each
position take one product along the axis containing that window.
Free the axial bonds internal to the window whose transverse
coordinate sum has the parity of their axial layer. Let $E$
record every other link. The three transverse periods are even
and no face contains two free bonds. Under the pure gauge
probability the free bonds given $E$ are independent.
Let $G_x$, for line $x$, be bounded in modulus by one and
Haar centered in that line product at fixed $E$. Everything
else in $G_x$ must be $E$-measurable. For $J_x$ allow arbitrary
unit-or-smaller fine rows Borel in $E$ in place of $uQ_b,vQ_b$
in (1), with the same finite list of matrix products over the
$p$ copies. We claim
$$
       \mathbb E_0\left|
          \frac1p\sum_{\substack{x\\\mathrm{lines}}}G_x J_x\right|
                         \le C\sqrt{A/p}\, d .                       \tag{3}
$$

Use the [information estimate (5)](overlap_spatial_information_dec22.md),
blob **1a2c0a7e12811a90cb1242599fe0381d7816658d**, and the
[massless specialization and product estimate (4)](overlap_spatial_grid_dec22.md),
blob **5154fb58378603a3d6eea398fc6cba717ae0ec62**. More
explicitly, first sample $E$, then two **conditionally independent**
arrays under the original conditional $\mathbb P_0$. Use $U'$
for the full field of the second copy, and $U$ for the first.
In a reference comparison, change only the first conditional
to the product pure conditional. The relative entropy of the
original joint probability to this reference is at most
$$
                              C A d^2 .                              \tag{4}
$$
Indeed the free bonds form a subset of the interval array of
information §3. By the chain rule expose its other links before
the free bonds. The divergence bound holds at every location
for $\mathbb P_0$, and $Ls\le C d^2$ with $s=\ell^{33}\beta^{-3/2}$.
Conditioning on the second array adds zero here.

Under the reference, at fixed $E,U'$, the $G_x$ are independent.
Write $\bar G_x$ for their conditional means. On a line with at
least $L/8$ good free bonds the absolute mean is at most
$C\beta^{3/2}\exp[-c(L/8-2)/\beta]$. The good test uses just
the staples, hence $E$. On all other lines use one. In the common
exterior law each line is bad with probability at most $C/\beta$.
Indeed every failed bond has an incident deficit bounded below
by a fixed constant as in [the good bond test §2](overlap_straight_grid_dec22.md),
blob **e9d4e6e78cc72e85cda82244e4c20c289faf3ce4**.
Translation invariance and the expected total deficit $CV/\beta$
give expected failed count at most $CL/\beta$ for a line.
There are at least $(L-2)/2$ free bonds on each.
Consequently the expected average of $|\bar G_x|$ is at most
$C/\beta$. This argument leaves the full exterior law unchanged.

## 3. Maximizing over the changes of the fermion matrices

Hold $E,U'$ fixed. For each matrix product in the list allow
the matrix at $U'$ plus an arbitrary complex correction of norm
at most a fixed $C_0$ and rank at most $r$. The same correction
is used on every line for a given product. Denote the resulting
array by $J_x(T)$ with $T$ now the list of corrections. Put
$$
       F_r=\sup_T\left|
            p^{-1}\sum_{\substack{x\\\mathrm{lines}}}
                       (G_x-\bar G_x) J_x(T)\right|,
                   \qquad 0\le r\le12V .
$$
The suprema are measurable by compactness and continuity in
the matrices. They change by at most $C/p$ on changing one
line. In the independent reference conditional,
$$
             \mathbb E_{\rm ref}[F_r\mid E,U']
                         \le C\sqrt{(1+r)/p}.                        \tag{5}
$$
Here is a verification that no dimension is hidden in (5).
Subtract an independent copy of the $G_x$ by Jensen. Swap
each pair independently, giving fair signs on the differences.
Condition on both lists. For a single correction evaluated on
rows $u_x,v_x$, with bounded fixed multipliers $z_x$, the
unnormalized expected signed supremum is at most
$$
 C_0\sqrt r\,\left(
     \mathbb E_\epsilon\left\|
        \sum_{\substack{x\\\mathrm{lines}}}
           \epsilon_x z_x v_x^T u_x
                        \right\|_{\rm HS}^2\right)^{1/2}
                                     \le C\sqrt{rp}.
$$
The Hilbert–Schmidt norm of a correction is at most
$C_0\sqrt r$ and only equal signs' indices survive the square
average. The fixed contribution costs $C\sqrt p$. For a
bounded product first split into real and imaginary parts.
Rescale the finitely many scalar factors to $[-1,1]$ and
use the [real contraction and polarization proof §2](overlap_arbitrary_rows_dec12.md),
blob **aef30e8778451c3777519b40004ed4cee4d90f24**.
Indeed a product of $j$ real factors is a fixed linear
combination of $j$-th powers of their signed averages, and
$t^j$ is $j$-Lipschitz on this interval. A bounded fixed
multiplier can itself be one factor. The signed supremum of
a linear combination is bounded by the sum of the individual
ones with their absolute coefficients. This proves (5),
including adjoints and conjugates, with no hypothesis on
overlap among the fine rows.

Let $F$ be the maximum over $r$ of
$F_r-C\sqrt{(1+r)/p}$ with the constant of (5). For $y>0$,
successive revelation of independent lines gives
$$
           \mathbb E_{\rm ref}\exp(y F)
                 \le(12V+1)\exp(C y^2/p).
$$
In fact at fixed $r$ the centered martingale increment for
one line has conditional range length at most $C/p$, so
Hoeffding's lemma gives the indicated quadratic bound after
summation. Sum the exponentials over $r$ and remove $E,U'$.
The entropy inequality, obtained by Jensen for the exponential
divided by the density ratio, and (4) give
$$
                   \mathbb E F
       \le C\sqrt{(A d^2+\log(12V+1))/p}\le C\sqrt{A/p}\,d .         \tag{6}
$$
This expectation uses the original joint probability.

Under that probability apply slab (1) and its product version
to all the listed matrices between $U'$ and $U$. Choose $C_0$
to include their kept changes. There is an admissible random
$r$ with mean at most $C A\beta^{-1/2}\ell^{12}$ and each
omitted operator has norm at most $C(N^{-\delta}/q^2+N^{-2})$.
The kept matrices may depend on every free bond. Their cost in
(6) is the extra $C\mathbb E\sqrt{(1+r)/p}\le C\sqrt{A/p}\,d$.
Telescoping the omitted operators costs $o(d)$. Restore the
means $\bar G_x$ using their absolute bound and $|J_x|\le1$.
This proves (3). Both field marginals were $\mathbb P_0$ when
applying slab (1). The pure conditional was used only for (5)
and the exponential moment.

## 4. Returning to the prescribed grid

Telescope the Haar integrations one edge at a time. Each
difference is at most two and Haar centered in the designated
edge. Choose the window to be the last $L$ slices **inside**
its width-$b$ cell along its direction. Use only transverse
translations, including for a thermal transverse coordinate.
Take all transverse positions of the other parallel products
in this same longitudinal cell together with the designated
position. Forbid differences of that position from any of
the others and their negatives. Greedy packing on the transverse
torus, removing the chosen point and the forbidden translates,
gives $p\ge A/(2a)$ copies. All designated lines are distinct.
No designated free bond is used by any other tested product in
any copy. Products along a different direction contain no axial
bond. The copied integrals are equal by translation invariance,
restoring the spin seam by site signs also on the translated
rows. The adjoint paths and the full matrices transform with
these signs. At a root the row coefficients are transported
in the same frame.

For each of the two rows of (1), in each fine cell omit the
columns in the last $L$ longitudinal positions in this estimate
only. The change has norm at most $\sqrt{L/b}$ since cell
supports are disjoint and the coefficient at each site is
$b^{-2}$ times a rotation. All surviving paths are monotone
inside their own cells. Since translations are transverse,
none uses a free bond from any copy. The modified rows are
therefore $E$-measurable and (3) applies. Restoring the rows
costs $C\sqrt{L/b}\le C d$ by the lower bound on $b$. The
cost per difference is at most $C\sqrt a\,d$. This proves
(2) for the original rows and full list.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
