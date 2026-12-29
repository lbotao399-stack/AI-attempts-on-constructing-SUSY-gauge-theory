# An absolute bound with two unrestricted heights

Use [Response](response.md), [Physical](../PositiveHistory/physical.md)
and the [finite spectral assignments](../PositiveHistory/finite.md).
The number $r$ of ordinary pairs is fixed. All absolute values below
are taken before averaging. Eigenvalues with multiplicity use their
whole projector. Distinct pairs can have the same height.

## 1. A finite inequality

For any two rows $v,u$ on the positive history, let $A_c(v,u)$
be the entry of [Envelope (1)](../PositiveHistory/envelope.md) at
the original height $c$. One may keep the physical centered part,
the unit, both, or neither. The flags can depend on this height,
the history, the ordered positions and the pairing. A separate
multiplier may inspect the entire tuple. Assume the absolute cell
sum of each pairing and that of the assembled value are almost
everywhere strongly measurable, and each squared inverse row norm
is integrable under the sea law. These are the hypotheses of
`integrated_value` in [CriticalStage](CriticalStage.lean). At fixed
cutoff the finite spectral sums are measurable for measurable rows,
flags, masks and cell assignments, by grouping equal ordered
eigenvalues and using their full spectral projectors. The positive
mass bounds the inverse norm by $1/m$.

Suppose every row has norm at most $R$, and
$\mathbb E_m\|vD_m^{-1}\|^2\le M^2$ for every row position.
For a nonnegative weight $w(c)\le Hc$, the entry obeys

$$
 \begin{aligned}
 \sum_{\substack{c\\\mathrm{heights}}}|A_c(v,u)|
     &\le R\|vD_m^{-1}\|,\\
 \sum_{\substack{c\\\mathrm{heights}}}w(c)|A_c(v,u)|
     &\le HR^2 .
 \end{aligned}                                                       \tag{1}
$$

Indeed $|A_c|\le\|vD_m^{-1}E_c\|\|uE_c\|$ by
[the physical estimate](../PositiveHistory/SeaPhysical.lean).
The massive height satisfies $d_c^2=c^2+m^2(1-c^2)\ge c^2$, so
$c\|vD_m^{-1}E_c\|\le\|vE_c\|$. Sum by Cauchy–Schwarz and
Parseval. [CriticalLine](CriticalLine.lean) proves both bounds
for the signed entries of an actual pairing.

For $r\ge2$ let $I$ be any nonempty set of distinct pairs of line
positions $(i,j)$ with $i<j$. Use the physical signed sum $Y$ over
all pairings of the $2r$ ordered slots. Group the tuples into any
measurable joint cells. In a pairing allow any complex multiplier
satisfying

$$
 |g(c_1,\ldots,c_r)|\le W
      \max_{(i,j)\in I}\prod_{k\ne i,j} w_k(c_k),
       \qquad 0\le w_k(c)\le Hc .                                   \tag{2}
$$

The masks, cells and weights may be chosen on each history with
common deterministic bounds. Each $w_k$ acts on its own height.
The bound on the **value** is

$$
 \boxed{\displaystyle
 \mathbb E_m\sum_{\substack{b\\\mathrm{joint\ cells}}}|Y(b)|
 \le (2r-1)!!\, |I|\,W R^2 M^2 (HR^2)^{r-2} .}                     \tag{3}
$$

Here $Y(b)$ omits the single $p_m$ already included in $\mathbb E_m$.
In the undivided convention put $p_m$ into $Y$ and use $[\,\cdot\,]_m$.
The double factorial counts the pairings.

To prove (3), majorize the maximum in (2) by a sum. For each $(i,j)$
the absolute sum on the same history factors over the independent
height labels. The $r-2$ weighted sums cost $(HR^2)^{r-2}$.
The other two cost $R^2\|v_iD_m^{-1}\|\|v_jD_m^{-1}\|$ where $v_i,v_j$
are the first rows in the ordered line entries. The mean of the
product of inverse norms is at most $M^2$ by Cauchy–Schwarz.
[CriticalCells](CriticalCells.lean), [CriticalMean](CriticalMean.lean)
and [CriticalStage](CriticalStage.lean) implement this proof,
allowing the sum in place of the maximum in (2). With one common
nondecreasing weight and all choices of $(i,j)$, the maximum omits
the two smallest heights, counting ties with their own positions.

There are two companion estimates. Restrict the sum to a measurable
event $A$ of sea probability $\mathbb P_m(A)$. With one fixed
unrestricted line the right side is at most
$(2r-1)!!\,W RM(HR^2)^{r-1}\mathbb P_m(A)^{1/2}$ by (1) and
Cauchy–Schwarz. With none it is at most
$(2r-1)!!\,W(HR^2)^r\mathbb P_m(A)$. If the one free position is
chosen from the tuple, sum over its $r$ possible locations.

## 2. Choosing the comparison before the sequence

Let $x=x_N$ be the running reference variable of
[Interval (1)](../overlap_window_interval_dec28.md).
Given a terminal plateau of index $J$, put $\eta=1/(4J)$ as in
[the earlier diagonal §§1–2](../../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-common-original-bare-trajectory-all-Holder-height-diagonal-dec28.md).
We keep **the power choice** $u=\lceil N^\theta\rceil$ of
[Start (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
since $\rho=L^{-\lceil\sqrt u\rceil}$ must beat every inverse
polynomial. We need the following slightly more precise choice
within the construction of that comparison.

The logarithm of the squared upper product, after removing the
spacing ratio, has the principal term
$-2\sum_{\substack{u\le k<N\\\mathrm{steps}}}(b_{X,k}+\delta_k)/\beta_{k+1}$
by [Product (5)–(6)](../overlap_window_product_dec28.md) and
Interval §§3–4. By Interval (3), $C_A=8$ and
$I=\log L/(8\pi^2)$ in that coefficient calculation. The deviation
of $b_{X,k}+\delta_k$ from $3C_A I/2$ is at most
$C_J(1+\sqrt I)$. [Weights (1)](../overlap_deletion_product_dec28.md)
gives the logarithmic coefficient
$3C_A\pi^2/(8\pi^2\cdot3)=1$.
Choose the allowed ratio $L$ first so that the loss in this
coefficient is at most $\eta/4$. After fixing $L$ and the other
plateau data, increase the onset so the uniform remainder of
Product (5) costs at most a further $\eta/4$. The wave coboundary
and summable terms in Interval §4 cost a fixed factor. Thus

$$
 \|M_uV_u\cdots V_{N-1}\|^2
    \le C\frac{a}{a_u}(x_u/x)^{1-\eta/2}.
$$

By the prefix bound of Interval §4 take $p\ge0$ with
$\|B_{s,u}\|^2\le C a_u (1+u)^p$.
Choose $0<\theta<1$ with $\theta(p+1)\le\eta/2$.
The variables $x_k$ are affine in $k$ on this plateau. Therefore

$$
 \|T\|^2
 \le C a x^{-1+\eta/2}(1+u)^{p+1-\eta/2}
 \le C a x^{-1+\eta}.                                                \tag{4}
$$

This choice keeps all three estimates of Start (2). It precedes the
selection of $N$ and uses the same $m$ in every line and in the sea.
The freedom is that of [Common §§1–3](../overlap_schedule_common_dec26.md).
There is no claim for arbitrary ratios fixed in advance.

## 3. Application to sharp values

Work first with an ordered spectral word of the rows in Response §3
and a bounded multiplier. Fixed coefficients on a bounded finite
roster can be absorbed into the row bounds. Replace each retained
ordinary row by $T$ with its original coefficients, and each prescribed
measured centered row by zero. For multipliers of modulus at most one
this costs at most the rapid comparison error of
[Physical (4)](../PositiveHistory/physical.md) and
[Envelope §3](../PositiveHistory/envelope.md), even with flags.
Write $\varepsilon_N$ for a bound decreasing faster than every
fixed inverse power of $1+N$ on the plateau.
By (4), [Response (1)](response.md) and Weights (1) we may take
$R^2=C a x^{-1+\eta}$ and $M^2=C x/a$ in (3) on the comparison.

In each matching order the assigned heights as
$c_{(1)}\le\cdots\le c_{(r)}$. The ordering is used only in the
mask. The original Grassmann ordering stays fixed.

* For any joint multiplier of modulus at most
  $\prod_{j=3}^r\min(1,xc_{(j)}/a)$, use $H=x/a$ in (3).
  The bound on the mean cell variation is
  $C x^{(r-1)\eta}+\varepsilon_N$.
  For $r=2$ there is **no weight** at either end of the spectrum.
  For $r=1$ the unrestricted bound is $C x^{\eta/2}+\varepsilon_N$.
* With $\prod_{j=3}^r\min(1,c_{(j)}/a)$ in place of this product,
  $H=1/a$ gives
  $C x^{-(r-2)+(r-1)\eta}+\varepsilon_N$.
  This includes a product of powers of the $r$ physical weights
  with exponents in $[0,1]$ whose sum is at least $r-2$.
  Indeed transfer the powers to the largest factors first, up to
  one per position. Each transfer increases or preserves the product.
  A factor with exponent zero is omitted even at height zero.
* On tuples where at most two lines can fall below
  $a x^{-1-\epsilon}$, with $\epsilon>0$, use the indicator of
  $c\ge a x^{-1-\epsilon}$ for $w$ and take $H=x^{1+\epsilon}/a$.
  For every event $A$ the following table bounds the mean absolute
  cell sum on $A$, including the comparison error. Let $j$ be the
  allowed number of lines below the threshold.

| $j$ | Bound at fixed degree $r\ge j$ |
|---|---|
| $0$ | $C x^{r(\eta+\epsilon)}\mathbb P_m(A)+\varepsilon_N$ |
| $1$ | $C x^{(r-1)(\eta+\epsilon)+\eta/2}\sqrt{\mathbb P_m(A)}+\varepsilon_N$ |
| $2$ | $C x^{(r-2)(\eta+\epsilon)+\eta}+\varepsilon_N$ |

The table applies to the entire interior above the stated lower
boundary, with arbitrary subdivisions including ties. The upper
edge is unrestricted. A selected opposite line in
$c\le a x^{-1-\epsilon}$, with every other line carrying
$\min(1,xc/a)$, instead gives $C x^{-\epsilon+(r-1)\eta}+\varepsilon_N$
by [Response (6)](response.md) on the comparison.

## 4. Actual uncut spectators and the diagonal

For **no** exempt lines one may leave any further prescribed
physical source sublist uncut. In the marked matching formula
[Cuts (3)](../overlap_window_contacts_dec28.md), delete the
occupied positions with the exact sign and retain the whole
coefficient $Y_{\widehat J}$ on the rest. This includes its
incident equations, births, coincidences and operator terms.
Apply [Sharp §§1–3](../../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md)
to change **only** the marked spectral ends at rapid integrated
error. Each remaining marked comparison line costs $HR^2$
pointwise by (1). Hence with $r$ marked lines the price on $A$ is

$$
  C(HR^2)^r[1_A|Y_{\widehat J}|]_m+\varepsilon_N .                  \tag{5}
$$

The same estimate applies to a joint mask on the marked heights
bounded by the product of the indicated weights, each at most one.
By [Paths §§2–3](../../mass_gap_d01_vanishing_sea_mass_20261229/paths.md)
the bracket is bounded, and for each fixed $q>1$ it is at most
$C_q\nu_m(A)^{1-1/q}+\varepsilon_N$.
Indeed retain the complete action of the incident rows on the
remaining exterior vector. Paths §3 replaces the whole remaining
coefficient by the corresponding reading on $Z_{\rm c}T^{m,\mathrm{ph}}_s$
at rapid cost. The norm is dominated by the linear positive measure
$\nu_m$ of [Source §3](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
times the absolute contact coefficients. Use their finite $q$ moments
in Paths §2, Hölder and the bounded physical operator costs at fixed
levels in Sharp §3. No inequality for an isolated term in the
incident action is needed. This argument does not allow extra
unbounded spectators on the two free lines in (3).

For the common schedule take $\epsilon=1/J$ in the table and (5).
Include the bounds for each finite list of degrees, periods, fixed
references and operator budgets in
[Selection §3](../../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
Increase each onset until all fixed constants in those estimates
are at most $x^{1/J}$ and the rapid errors after the displayed
powers are at most $x^{-J}$. This is possible at fixed $J$ before
advancing the common delayed start. Consequently for each fixed
degree and each $\sigma>0$ the table bounds the absolute variation
by $x^\sigma$ eventually. Events of probability at most $x^{-\sigma}$
give vanishing contributions in the first two rows, by choosing
the power loss smaller than $\sigma/2$. The same conclusion holds
in (5) for $\nu_m(A)\le x^{-\sigma}$, for example with $q=2$.
The mass and physical cutoff limits and then the local period
limit retain [Limits §§1–2](../../mass_gap_d01_common_residual_trajectory_20261229/limits.md).

These are bounds on sharp values, distinct from the rapid error in
[Physical (4)](../PositiveHistory/physical.md). The estimate $x^\sigma$
for every fixed $\sigma>0$ leaves open a constant bound.
[Examples](sharpness.md) show why this matters.
