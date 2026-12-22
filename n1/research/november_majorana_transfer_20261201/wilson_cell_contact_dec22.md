# The original Wilson contact moments at fixed physical side

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at D02–D04 and E10. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Input and task](wilson_cell_target_dec22.md).
Use [series (1)–(4)](wilson_cell_series_dec22.md) at
**506c058611ea5ac8571882a0d17c05b82f66b9bc**, in both domains there.

## 1. Restoring all the original powers

Let $\mathcal I_{\rm raw}$ denote the full ordered generating
series with $O$, $\mathcal E$ and $\exp(\sum_z Y_z)$, without
a curvature subtraction. For degree $r$ in all $f$ variables,
retain the entire exterior algebra of both types of odd tags.
Use the series norm without $t$ variables. Write $\epsilon$ for
the right side of series (4), second line, and $\langle\cdot\rangle$
for the original normalized integral including all gauge products.
Then
$$
 \boxed{\displaystyle
  \left\|[r]\left(\mathcal I_{\rm raw} -
          E\left\langle O\exp\!\left(
               \sum_{z\ {\rm cells}}\mathcal Q_z\right)
                              \right\rangle\right)\right\|
   \le \beta^{5\lfloor r/2\rfloor}\epsilon .}                         \tag{1}
$$
Indeed set all $t_z=1$ on the two sides of series (3) **at that
degree**. Each $t_z$ uses two $f$ variables. Removing the weights
therefore costs at most the displayed factor by absolute summation.
The comparison uses the constant density in $W$ in series (4).
For the unmodified $r$th coefficient the bound without
$\epsilon$ is $C\beta^{5\lfloor r/2\rfloor}$ by the first line of
that estimate. For odd $r$ the comparison is zero. At any $r$
the part without complete equation–ordinary matching is small
in the sense of (1).

Take $B=3^{\lfloor j/6\rfloor}$. The right hand side tends to zero
for **all fixed orders on this one sequence**, and uniformly through
$$
               r\le\frac{\log(1/a)}{10\log\beta}.
$$
Indeed the lost power is at most $a^{-1/4}$. This last estimate uses
ordinary power-series coefficients, including their factorials.
For a given fixed number of ordered insertions any factorials
needed to recover the multilinear coefficients are fixed. Summation
against an arbitrary bounded joint lattice test is allowed by the
absolute coefficient norm, with the corresponding sup norm factor.
In particular the comparison remains after keeping the unmodified
coincident sites. For $B$ growing faster than every power of $\beta$
and with $B\le a^{-1/5}$ the same comparison tends to zero at
every fixed order. For a specified fixed order it suffices to take
$B$ the least ternary power above $\beta^K$ with
$K\ge3$ and $4K>9+5\lfloor r/2\rfloor$.

For example the original four-clover coefficient has **three**
pair terms. For one partition take the two color inner products
in (2) of the series, multiplied by $a^4/(3g^2)$ per pair and
with the two sites of each pair in one small cell. Sum over
all such positions, including the case of one cell for all
four sites. Take one original signed expectation with $O$ of
the product of both scalar contractions. Sum over the partitions.
The errors tend to zero by (1). There is no assertion of
independence of the two scalar contractions.

## 2. Several physical sides in one source series

Allow any fixed finite list of sides $b_i=3^{n_i} b$ with fixed
integers $n_i\ge0$, using common grid origin. They divide all
periods for large $j$. Observe the needed $b$-grid links together
with the previous observations. Every path from the corner of
a $b_i$-cell to a fine site $u$ goes first along a bounded
number of these $b$-grid products to the corner of the $b$-cell
of $u$. This follows from the digit order. Write $A_i(u,W)$
for this first adjoint transport back to the larger corner.
Thus the full clover field there is $A_i(u,W)R_u F_{\mu\nu}(u)$,
and analogously for the two odd fields with the original seam
signs. The clover covector at $u$ in all the previous formulas
is replaced by
$$
                \sum_{i\ {\rm side\ labels}} f_{i,u,\mu\nu} A_i(u,W).
                                                                    \tag{2}
$$
Apply the corresponding substitutions to $\xi_u,\zeta_u$ and
to $E$ itself. Equation subtraction is bilinear in its rows, so
the substitution yields exactly the prescribed mixed contacts.

The substitutions are bounded in the coefficient norm after a
fixed enlargement of $R$. Here are details for the Fourier norm.
Use the usual orthonormal magnetic bases on $SU(2)$. Each matrix
coefficient of a Fourier expansion with matrix entries as functions
has weight $d_l^s$ in $\mathcal A_s$, since inversion already
includes $d_l$. In a product of two matrix entries, at each output
spin the row and column have at most one magnetic weight apiece
by addition of weights. The sums of squared Clebsch–Gordan
coefficients over all output spins for the input row and column
are both one. Thus the sum of absolute products is at most one by
Cauchy–Schwarz, and $d_{\rm out}\le d_{l_1}d_{l_2}$ by dimension.
This proves submultiplicativity, also in the product group and
with conjugates. Equivalently any fixed basis can be used on the
finitely many additional edges by using the magnetic bases for
the estimate and absorbing a fixed polynomial in the dimensions
there in a larger initial $s$. Each entry of $A_i$ has bounded
norm because the number of steps in (2) is fixed. Column sums
over the finitely many side and component choices per tag are
bounded. This proves the assertion for both commuting and odd
substitutions, first on polynomials then by absolute summation.

The right side of (1) after substitution is obtained by first
forming the scalar moments with the $b$-grid observations integrated
and **then** inserting the matrices (2) as functions of $W$.
For the unobserved reading integrate those functions against
product Haar. This retains the correct correlations of coincident
grid steps, also in the equation contacts. If some products alone
were requested, integrating the additional variables drops their
nonzero Fourier lists. In particular one does not take independent
color averages on the two sides of a shared step.

## 3. A quantitative test of the remaining scalar moments

For an aligned pair of planes $p,p'$ (possibly different) and a
ternary side $d$, let
$$
 K_d(p,p')=\frac{1}{3d^4g^2}
   \sum_{\substack{u,v\in[0,d)^4\\{\rm fine\ sites}}}
   \left\langle
        R_{0,u} F_p(u)\cdot R_{0,v}F_{p'}(v)\right\rangle .           \tag{3}
$$
Here $R_{0,u}$ uses side $d$ in (3); $K_d$ refers to the same
cutoff and mass on both sides of every comparison. Components
at one large root use the inverse color metric with this scalar
coefficient by independent gauge rotations at that root.
The factor $d^{-4}$ normalizes the pair sum by its site count.
This is exactly the response to the indicators of one cell
divided by its physical volume. For a smaller and larger cell
of sides $h\le d$ with the same corner write $K_{h,d}$ for (3)
with the **first** sum restricted to the smaller cell, still
using $d^4$ in the denominator. The shorter paths agree exactly.

For all $1\le h\le d$ that are nested ternary sides within a fixed
multiple of $b$, uniformly on the two domains of the series,
$$
 \boxed{\begin{aligned}
    |K_d|&\le C\beta^5,\\
    |K_d-K_h|&\le C\beta^9/h^4,\\
    |K_{h,d}-(h/d)^4 K_h|&\le C\beta^9/d^4 .
 \end{aligned}}                                                      \tag{4}
$$
To prove this directly, contract the common prefix at each pair.
For the relative tree distance $d(u,v)$ the signed expectation of
the two leaves, including $g^{-2}$, has modulus at most
$C\beta e^{-c d(u,v)/\beta}$ by [rotations §3](wilson_cell_rotation_dec22.md).
This argument for a single path needs no intervening grid or
occupancy assumption. Sum the second endpoint for the first bound.
For each step between ternary sides $L$ and $3L$ the pairs inside
the same $L$-cell give exactly $K_L$ after division by $(3L)^4$,
by translation and prefix cancellation. For any two distinct
$L$-cells the total of the exponential is at most $C\beta^8$ by
rotations (3). There are at most $3^8$ ordered cell pairs.
Sum the geometric series of errors $C\beta^9/L^4$ starting at
$L=h$. Finally, to leave the initial $h$-cell the path from a site
there to an exterior point must meet its corner or one of the four
next axial corners at distance $h$ from it. This is the first
coarse edge leaving that small cell, traversed in either direction.
For each such corner the two independent distance sums cost
$C\beta^8$ together, including all possible exterior sites.
This proves the last line.

In particular for $h/d=1/3$ and $d=b$, the unsubtracted
combination $K_{h,d}(01,02)-3^{-4}K_d(01,02)$ tends to **zero**.
The same conclusion holds for every fixed ternary ratio in $(0,1)$.
It rules out extrapolating the microscopic Gaussian contact formula
to fixed physical cells. In fact on the cube, already at $m=0$,
first holding the two sides fixed as the cutoff is removed and
then increasing them at this ratio gives instead the **strictly
negative** value in [raw contacts (3)–(4)](wilson_raw_contact_dec22.md),
blob **2d1df00f8f9f1c5991406ef89a9663de21c5bab2**. For that comparison
one can apply (4) of [the raw hierarchy](wilson_raw_hierarchy_dec22.md)
with smooth tests and one color at both insertions. At fixed sides
translation invariance and the vanishing of pairs at distinct roots
give exactly (3) in the limit per unit diagonal integral: replace the
test by its common-corner value with error $C_{h,d}a\beta$, by the
one-pair bound, then use the mesh $ad$. For equal sides the
off-plane term vanishes by coordinate reflection in that Gaussian
calculation. Taking the two sides to infinity afterwards gives
the negative difference just stated. The mass $m=0$ belongs to
the cube complement used here for all sufficiently large cutoffs.

Neither comparison proves uniform boundedness of (3) at growing
sides, or bounds its full joint scalar moments by cutoff-independent
constants. Formula (1) locates those remaining coefficients at
shrinking physical range with the same original signed integral.
The inserted local quadratic in (3) of the series gives one
controlled contact prescription. It does not fix the physical
renormalization of every gauge singlet or tune the Wilson mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
