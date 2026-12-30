# Grouped spectral variation from sign choices at the first quartet

Keep [signed.md](signed.md), including the original gauge density and
normalization, signs and powers of $a$. Use $r=h+2$ and the same two
windows. We now keep **every list** of heights and group equal lists
before taking the absolute value. This is the variation convention of
F/sources (16), (20). Only ordinary sources occur.

Define an auxiliary real sign $\epsilon_c=\pm1$ for each **distinct**
allowed mixed height $c$ at fixed links. In a centered word replace
the cross block $\kappa_c J$ by $\epsilon_c\kappa_c J$.
The kernel top and $p_*$ stay fixed. Equivalently weight each list by
the product of the signs of its positive marks, with multiplicities.
Write $P_{r,W}^{\epsilon}$ for the resulting paired test with the
source sign of signed.md. Define
$$
 \begin{aligned}
 \mathfrak b_W&=\sup_{\text{physical pairs}}
     z_h^{-1}\int\max_\epsilon P_{r,W}^{\epsilon}\,d\mu_B,\\
 \mathfrak t_{j,W}&=\sup_{\text{physical rows}}
     z_h^{-1}\int\sum_{\text{lists }\ell}
                |T_{j,W}[\ell]|\,d\mu_B .
 \end{aligned}
$$
Choose the physical tags once, independently of the gauge links.
The maximum is **inside** the integral. It is measurable by spectral
sorting, grouping ties and taking a finite maximum at every cutoff.
Only the cross contractions are changed in the auxiliary test.
There is no alteration of the determinant weight or the period class.
In detail give each positive-height quadratic a commuting variable
$t_c$, prior to exponentiation, also at unit height for the ordinary
diagonal when present. Expanded in a skew basis at that height,
the power of $t_c$ counts the number of selected slots. Thus
the monomials encode the grouped lists of F (16) exactly, including
repeated heights. Zero marks are forced. The centered subtraction
and its reversal use the same variables throughout.
Every $P_{r,W}^{\epsilon}$ is nonnegative by the square formula of
signed.md for $s=h$ and the pure kernel determinants for $s=h+2$.

With $\lambda=a\rho^2$ and $\delta=(1+\log\beta)\beta^{-7/120}$,
$$
 \boxed{\begin{aligned}
 \mathfrak b_W&\le\mathfrak t_{r,W}\le C\mathfrak b_W,\\
 \mathfrak t_{h,W}&\le C_d\lambda^h,\qquad
 \mathfrak t_{h+1,W}\le C_d\lambda^{h/2}\sqrt{\mathfrak b_W},\\
 |\sqrt{\mathfrak b_{L_0}}-\sqrt{\mathfrak b_{F_0}}|
      &\le C_d\lambda^{h/2}\delta .
 \end{aligned}}                                                     \tag{G1}
$$
In particular this has the same filter error as in (S2), even
when the number of distinct heights is unbounded.

## An elementary finite-dimensional observation

For real vectors $u_c$ in dimension $D$,
$$
 \max_{\epsilon}\|\textstyle\sum_c\epsilon_c u_c\|
 \le \sum_c\|u_c\|
 \le D\max_{\epsilon}\|\textstyle\sum_c\epsilon_c u_c\| .
$$
Indeed the sum of norms is at most the sum over all coordinates
of their absolute sums. Each coordinate sum is attained by choosing
signs for that coordinate. Use real and imaginary coordinates
separately for complex vectors. In this application $D\le16$.
One can equally use the largest of at most $D$ such sign choices
for this comparison in a fixed frame. For the paired test in (G1)
the projected vectors occupy at most one quaternionic dimension.
If their total length is $L_v$, their sign maximum lies between
$L_v/4$ and $L_v$. This gives a test with no sign search at all,
up to a factor of 16 in the squared norm. The total lengths are
invariant under changes of paired basis.

## Proof

The first lower bound follows from the triangle inequality. To see the
upper bound, the case $s=h+2$ has only the zero list and was proved
in signed.md. On $s=h$, keep the notation of (S3) and write
$v_j=\sum_c v_{j,c}$, grouping **all** lines of height $c$ in this column.
By multilinearity and the projected area bound there, the sum of
the absolute list coefficients is at most
$$
 a^r c_h\Delta(U)
 \left(\sum_c\|Q_Uv_{1,c}\|\right)
 \left(\sum_c\|Q_Uv_{2,c}\|\right).
$$
Taking absolute values on the two assignments of distinct heights
separately is an upper bound even when they cancel. Bound the product
by half the sum of squares. By the finite-dimensional observation
each square costs at most $16^2$ times a maximum of a signed square.
For each sign choice the paired Gram expansion of signed.md
sums the resulting weight over $h+1$ complete $A$ pairs and one
opposite pair. Move the maximum through this finite sum by bounding
it by the sum of the individual maxima. All these coefficients have
the required physical tags. Dropping the restrictions on strata
after using positivity, and summing the fixed number of chirality
choices, gives the first line of (G1).

At $j=h$ nothing changes. At $j=h+1$ necessarily $s=h$ and the
counts are $2h+1$ and one. Use the corresponding stack of the
$2h+1$ kernel-side rows. For $h=0$ choose plus first.
There is only one cross column, so the integrated variation is
bounded by integrating
$$
 a^{h+1}c_h\Delta(U)\sum_c\|Q_Uv_c\|.
$$
The same determinant bound holds for this single appended column
by complex Cauchy–Binet. Bound the sum of lengths by the sign
maximum with a fixed factor. The squared expression now factors
as a constant times
$$
 (a^h c_h\Delta(U))
 \left(a^r c_h\Delta(U)\max_\epsilon\|
                    Q_U\textstyle\sum_c\epsilon_c v_c\|^2\right).
$$
The first factor is a sum of the paired $h$-tests. The second costs
a fixed sum of the maximized paired $r$-tests. Use Cauchy–Schwarz in
$d\mu_B/z_h$. Deficient kernel columns give zero throughout.

For the last line of (G1), use a common sign list, extending low
choices arbitrarily. Each high-column bound of signed.md is
unchanged by the signs since the operator norm of a signed block on
each interval is unchanged. The inequality
$|\max f-\max g|\le\max|f-g|$ applies to the square roots at fixed
links. The same good-set and bad-set bounds then give the last line.
In particular no entropy factor is paid for sign choices.

## Positive integral written without auxiliary signs

For a fixed physical paired test with $s=h$ and compatible counts,
use the actual $h+1$ pairs of chirality $A$ and the one opposite
pair, as in (S2). Set
$$
 Y=a^r c_h\Delta(U)\left(\sum_{0<c<1}\|Q_Uv_c\|\right)^2 .
$$
Set $Y=0$ for incompatible counts or rank deficiency. On $s=h+2$
instead take $Y$ equal to the paired pure kernel value with its sign
included as in $P$, and elsewhere take zero. Thus
$$
 \mathfrak b_{F_0}\ \le\
     \sup_{\text{physical pairs}}\frac1{z_h}\int Y\,d\mu_B
 \ \le\ 16\,\mathfrak b_{F_0}.
$$
The kernel term in this integral can have positive weight, even
though $c_h=0$ there. The high modes have a uniformly small
additive effect on its square root in the sense of (G1).
The two filters and a sign-free test based on $Y$ consequently
have equivalent boundedness and vanishing properties.

Finally write $\mathfrak o_{r,W}$ for the analogous variation of
the original ordinary word. The restoration in signed.md applies to
list variation as well. For one diagonal quadratic entry the sum
over heights of its absolute values is at most $a$ times the product
of the corresponding band-projected row norms, by orthogonality
and Cauchy–Schwarz. Multiplication concatenates lists and the
triangle inequality bounds grouped variation by the product
of variations. With $q_{L_0}=\lambda$, $q_{F_0}=a$, this gives
$$
 \big|\mathfrak o_{r,W}-\mathfrak t_{r,W}\big|
 \le C_d\{q_W\lambda^{h/2}\sqrt{\mathfrak b_W}
              +q_W^2\lambda^h\}+e^{-c_d V\rho^2}.
$$
Here one uses the fixed-degree bad-set estimate of signed.md also
for products of the diagonal entries, by L/lists §2. Absorbing
the square-root term proves that boundedness or convergence to zero
of the displayed $Y$ integral supremum is necessary and sufficient
for that same property of $\mathfrak o_{r,L_0}$.
The same equivalence holds for the radius-summed norm at this
fixed degree and any fixed $R>0$. The upper bound costs
$R^{2r}/(2r)!$, and the lower bound uses only the chosen $2r$ tags
with radius $R/(2r)$ each.

The criterion still needs a genuine integrated upper bound. A test
without the maximum or the total lengths controls signed sums by
signed.md. Such a test alone need not control variation by the
paired-coordinate example there. No asymptotic lower bound for the
deleted-law expectation $\mathbb E_{\nu_r}\sigma_r^2$ follows.


### Fixed profiles versus the unit ball

For **boundedness** one can replace the supremum condition on
$\mathfrak o_{r,L_0}$ by bounded variation for every fixed tuple
of ordinary physical tags on the given compact support, with a
bound allowed to depend on the tuple. Indeed the spinor space
of $C^1$ functions supported in a fixed closed compact subset of
the lift is Banach in its $C^1$ norm. At each cutoff and fixed
choice of clover or polar columns the grouped coefficients define
a continuous multilinear map in the $2r$ spinors, with target
$L^1(d\mu_B/z_h;\ell^1)$ over the finite lists. Index the latter
measurably by ranks of sorted distinct heights, padding with
zeros. Continuity follows directly from finite sampling and
the complementary minors, with a cutoff-dependent bound.
Compose with every norm-one scalar dual functional of each
target. Pointwise boundedness of this scalar family implies
uniform boundedness on the product of unit balls by applying
the uniform boundedness principle in each argument in turn.
There are finitely many column choices. This reasoning gives no
uniform vanishing from pointwise vanishing. It also cannot turn
a signed expectation into a total-variation estimate without
the additional height information.
