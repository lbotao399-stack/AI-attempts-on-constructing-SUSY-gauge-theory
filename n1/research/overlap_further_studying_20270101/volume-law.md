# The homogeneous signed sectors and the one remaining collision parameter

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the common massless four-AP
trajectory and the hypotheses of [Marginal mass](marginal-mass.md),
including the completed multiple-cell bound of
[Limits (8)](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md).
We use the original saturated measures of [Sectors](sectors.md).
In particular there is no removal of diagonal configurations
in the bare observables. The transport condition below is separate.

## 1. Statement

Let $L$ be the side, $V=L^4$, and use $N$ for the fine cutoff.
Write $d=2k$ and
\[
       M_k=\frac{(2k)!\,z^{2k}R_k}{V^{2k}R_0},\qquad M_0=1 .
\]
Here $z$ is the calibrated coefficient on the site mass mark
without the factor of inverse spacing cubed. Fix a nonzero
real smooth compact profile $h$ of integral zero and put
\[
        c=\max\{0,A_1(h)/\textstyle\int h^2\},\qquad
                    \lambda=2c/V .                                  \tag{1}
\]
All three quantities $M_k,c,\lambda$ are measured at the same
period and cutoff. Errors tending to zero mean that the upper
limit of their absolute value in the cutoff followed by the
upper limit in the period is zero, along the selected sequences.

Fix a smooth nonnegative unit-integral bump $\phi$ of compact
support, periodized on the torus, with $\phi_x(y)=\phi(y-x)$.
Let $F_j(x_1,\ldots,x_{2j})$ be the **bare** polarized mass
reading with these profiles, the factor $z^{2j}$ and the original
denominator. For any fixed $b$ larger than twice the support
diameter define
\[
    J_j=\frac1{V^{2j}}\int_{\min_{i<l}|x_i-x_l|_{\rm per}>b}
                 F_j(x)\,d^{\,4(2j)}x,\qquad J_0=1 .                  \tag{2}
\]
Use the periodic sup distance. For every fixed $k$ one has
\[
        M_k=\sum_{j=0}^k
          \frac{(2k)!}{(2j)!\,2^{k-j}(k-j)!}
                         \lambda^{k-j} J_j
                   +o\big((1+\lambda)^k\big).                        \tag{3}
\]
The $J_j$ are nonnegative and bounded in the ordered limits.
Formula (3) does not require transport or a nonzero chiral square.
It uses bounded moments **after** a local scalar removal. No
uniform integrable bound on a rooted infinite-volume connected
correlation is used.

Suppose additionally that $\xi>0$ and for each $j\le k$
the separated averages satisfy $J_j=\xi^j+o(1)$. This is the
part of [Transport §1](transport.md) needed here. Then
\[
 \begin{aligned}
 \frac{R_k R_0^{k-1}}{R_1^k}
   &=\frac{2^k}{(2k)!}
       \sum_{j=0}^k\frac{(2k)!}{(2j)!\,2^{k-j}(k-j)!}
                  (1-\theta)^j\theta^{k-j}+o(1),\\
 \theta&=\frac{\lambda}{\xi+\lambda},\\
 \boxed{\qquad
   \mathcal R=\frac{2R_0R_2}{R_1^2}
          =1-\frac23(1-\theta)^2+o(1) .\qquad}                        \tag{4}
 \end{aligned}
\]
Thus in this regime the necessary and sufficient **contact**
test for all the two-branch ratios is just $c/V\to0$. It
suffices even if $c$ itself is unbounded as a function of period.
The limit $\mathcal R=1$ occurs precisely when $c/V\to\infty$.
In that case all fixed-$k$ ratios are $1/k!$. No assumption on
the existence of a limit of $c/V$ is needed for (4). In particular
$\mathcal R$ alone determines its subsequential compactified values.
The occurrence of the independent-event ratios would not by
itself imply independent microscopic events.

## 2. Uniformity after subtracting one number

For a smooth source $f$ let $B(f)$ denote the finite bare series
of [Chiral contacts (3)](chiral-contacts.md), with its scalar
variable absorbed into $f$. Work only to fixed degree and use
ordinary distributional integrals on the continuous torus for
the following scalar:
\[
                 \widetilde B(f)=e^{-c\int f^2}B(f).
\]
Let $\widetilde F_j(x)$ be its coefficient of $t_1\cdots t_{2j}$
on $f=\sum_i t_i\phi_{x_i}$. Then
\[
          \limsup_L\limsup_N
                \sup_{x_i\in\mathbb T_L^4}|\widetilde F_j(x)|
                           \le C_{j,\phi}.                           \tag{5}
\]
We justify the supremum **inside** the two limits.

First use the common completed functional of
[Products (3)–(8)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
For the calibrated pure singletons use the finite moving vectors
of Chiral contacts §3. Their coordinates are uniformly bounded on
the ordered tail. At each fixed period the compact translation
family of each profile has finite nets in all the required smooth
norms, and the finite-cutoff estimates at this period give
equicontinuity on their products. Thus along the selected sequence
the cutoff bounds for the limiting matrices apply to the limsup
of the supremum. Equivalently take a sequence of maximizing center
tuples at that period, extract convergent centers, and compare
to those fixed centers by the fixed-period seminorm estimate.
This argument uses no volume uniformity at finite cutoff.

For the period bound use the multiple-cell assertion immediately
after Limits (8) and the choice of offsets in Limits §5. In each
axis take a fixed allowed side $\ell$ sufficiently large that the
$2j$ projected support intervals enlarged by the margin and grid
rounding cannot exhaust all offsets modulo $\ell$. On the circle
the same count works for a wrapping interval by lifting it as one
interval. Since $\ell$ divides every sufficiently large selected
period and the number of cells is even, each mark then sits in
one cell with the specified margin. There are at most $2j$
occupied cells. Group the factors in a cell, and leave all others
empty. The bound is uniform in the cell locations and includes
coincidences among labels of the same cell. This works for all
subsets and hence for the logarithm through the required order.
The scalar translation average of
[Translations (5),(7)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md)
preserves this bound by averaging the logarithm and exponentiating
at fixed degree. One may average also over proper signed
permutations in the scalar comparison, since the uncompleted
pure source is invariant under that change of coordinates. This
requires just finitely many additional rotated profiles.

It remains to compare this completion to $\widetilde B$. In the
logarithm only the two- and four-label terms can change. The
finite scalar difference is a sum of lattice quadratures of
constant coefficients times products of derivatives of total
order at most two for a pair and zero for a quartet. This is the
finite source argument of Chiral contacts §3 and Marginal mass
§2. Replacing each quadrature by its integral costs $o(1)$
uniformly in the translates **at each fixed period**. Indeed the
finite scalar coefficients grow at most polynomially in the
inverse spacing there and the mixed profiles have bounded
derivatives of every fixed order uniformly on that compact
translation family. Poisson summation at sufficiently high order
applies. After integration by parts and the finite rotation
average the difference has just the forms
\[
              a\int f^2 + b'\int\sum_\mu(\partial_\mu f)^2
                                    + e\int f^4 .                    \tag{6}
\]
These are the differences from the common completion. They need
not equal the coefficients relative to $T^*$ in Marginal mass.

To see that $a-c,b',e$ are bounded in the ordered limits, evaluate
the difference with $\log\widetilde B$ on fixed compact profiles.
Each reading of the completion is bounded as above, and each
reading of $\log\widetilde B$ is bounded by Marginal mass (1)
and §3. The two quadratic functionals are independent on a bump
and a nontrivial dilation of it, since they scale by powers four
and two. The quartic functional is nonzero on that bump. Invert
these fixed finite tests. This argument bounds the actual
coefficients in (6) after the one subtraction without requiring
any individual limit of a divergent scalar. Polarized integrals
of these three local forms on the translated bumps are uniformly
bounded, since their nonzero integrands are confined to one
bounded support. Exponentiating through order $2j$ proves (5).

## 3. Integrating on the full torus

Put
\[
            \widetilde M_j=(2j)![t^{2j}]\widetilde B(t/V)
\]
with the argument denoting the constant profile. Since
$\int_{\mathbb T_L^4}\phi_x(y)\,dx=1$ also for each individual
lattice site $y$, multilinearity gives the exact identity
\[
      \widetilde M_j=V^{-2j}\int \widetilde F_j(x)\,d^{\,4(2j)}x .
\]
The local subtraction does nothing to a polarized coefficient
on disjoint supports. Thus $\widetilde F_j=F_j$ on the domain
of (2). The complement has normalized volume at most
$\binom{2j}2(2b)^4/V$. By (5)
\[
               \widetilde M_j=J_j+O(1/V)                             \tag{7}
\]
in cutoff limsup, uniformly over sufficiently large selected
periods. In particular $J_j$ is bounded, and changing $b$ to
another fixed larger threshold costs $O(1/V)$ there. The exact
finite relation for the constant source is
\[
           B(t/V)=\exp(\lambda t^2/2)\,\widetilde B(t/V).
\]
Restoring factorials proves (3), with error actually bounded by
$C_k(1+\lambda)^{k-1}/V$ in the sense of a bound on the limsup
of the quotient by that power. This stronger form follows since
the $j=0$ term has no error.

For (4), $M_1=\xi+\lambda+o(1)$, which is bounded below away
from zero. Divide (3) by $M_1^k$ and multiply by $2^k/(2k)!$.
At $k=2$ the numerator before this last normalization is
$\xi^2+6\lambda\xi+3\lambda^2+o((1+\lambda)^2)$.
The displayed alternatives follow since $0\le\theta\le1$ and
the polynomial for $\mathcal R$ is strictly increasing there.

## 4. A collision-insensitive measurement

Even without determining (1), under the separated-average
hypothesis the coefficientwise statement
\[
       e^{-\lambda t^2/2}B(t/V)\ \longrightarrow\
                         \cosh(\sqrt{\xi}\,t)
\]
holds through the tested orders. In particular
\[
    \frac{z^4}{V^4}
       \left(\frac{R_2}{R_0}-\frac{R_1^2}{2R_0^2}\right)
                       \longrightarrow -\frac{\xi^2}{12}.            \tag{8}
\]
The subtraction must be performed at the same regulator. If
$\lambda\to\infty$ then (3) and boundedness of $J_j$ already
give the ratios $1/k!$ **without** the transport hypothesis.
If $\lambda$ stays bounded, the values of the separated averages
matter. Neither their approach to $\xi^j$ nor the limit of
$\lambda$ on the physical trajectory is proved here.

## 5. The positions of the zero-mode marks

Assume now the full (T) in Transport for each order up to $k$
on a common family of bumps, and $\xi>0$. On the labels
$1,\ldots,2k$ let $P$ run through all partial matchings including
the empty one. Assign the following probability to each **labelled**
matching:
\[
         w(P)=\frac{\lambda^{|P|}\xi^{k-|P|}}
                         {\sum_{P'}\lambda^{|P'|}\xi^{k-|P'|}} .
                                                                    \tag{9}
\]
Give each block, singleton or pair, an independent uniform position
on the unit four-torus. Repeat the position on both labels of each
pair. For an arbitrary fixed physical $R>0$, draw the graph on the
actual marks of $\Pi_k$ joining labels whose periodic distance is
less than $R$. The joint law of this graph and the positions divided
by $L$ agrees, up to $o(1)$ in bounded Lipschitz tests, with (9),
its graph $P$ and the repeated positions. The same conclusion holds
without (T) if $\lambda\to\infty$, with just the uniform perfect
matching law. The definition of $\Pi_k$ is needed only on the tail
where the total mass is positive.

For the proof take $h_0<R/20$ and use (T) with $\phi$ supported
within radius $h_0$ (independent of the calibration profile $h$).
With normalized Lebesgue measure $dx/V$ on each torus put
\[
       K(x,y)=V\int\phi_x(u)\phi_y(u)\,du .
\]
It is a symmetric probability kernel supported at distances at
most $2h_0$. Exactly at the regulator, polarization gives
\[
      F_k(x)=\sum_P \lambda^{|P|}
          \prod_{\{i,j\}\in P}K(x_i,x_j)
          \ \widetilde F_{k-|P|}(x_{\rm single}).                  \tag{10}
\]
The density $F_k/M_k$ is precisely that of the actual positions
after shifting each by an independent vector of length at most
$h_0$ with reflected bump density. For each summand (5) bounds the
singleton factor, and (T) replaces it uniformly by
$\xi^{k-|P|}+o(1)$ when singleton separations exceed $12h_0$,
by the path construction in Transport. The exceptional set has
normalized integral $O(1/V)$ against the product of the indicated
kernels. Thus the shifted probability differs in total variation by
$o(1)$ from the mixture (9) with each pair distributed by $K$.
Here (3) bounds the normalizing denominator below by a positive
constant times $(1+\lambda)^k$. When $\lambda\to\infty$, (5)
alone permits retaining only the perfect matchings in (10).

The probability of any two labels from distinct blocks within
$R+2h_0$ in the mixture is $O_R(1/V)$ by uniform independent
marginals. No pair in the mixture has distance in the interval
$[R-2h_0,R+2h_0]$ except on that event. Consequently undoing
the shifts preserves the graph with probability $1-o(1)$ and
moves scaled positions by at most $h_0/L$. In the mixture we
can identify each pair's two coordinates at cost at most
$2h_0/L$ using its first coordinate. This proves the joint
assertion. In particular almost all fixed-distance collisions
are disjoint pairs in this regime, even for orders at which the
original kernel determinant allows higher multiplicities.

[Exact checks](test_np_volume.py) verify polarization, the
factorials, inversion of the scalar removal and the branch
ratios. They supply no transport or cutoff estimate.
