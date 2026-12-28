# From the shifted overlap pair to the physical mass field

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2, E12.2, E15.2, E16.2 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **44a194c3dfda82840e7c292453ee74150a4e52f6**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use two exact integrations of Common (1) on one and the same microscopic law. Use the fixed ratio for the estimates below and retain the increasing schedule for the current and all physical coefficients. Use Running §2 for the four spin signs.

* [MassResponse](overlap_ward_mass_response_dec28.md)
  **f35093409b513bee775cb40b777b473c3885dc02**.
* [MassIntegral](overlap_ward_mass_symbol_dec28.md)
  **9db9c35f2e7b8fbd1d67d51eaeb2e98cf2aa3c81**.
* [MassTree](overlap_window_tree_dec25.md)
  **002b3d6d8e26d18537b122bae1a9df1d572a4d68**.
* [MassLoop](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.
* [MassMatch](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Log](overlap_window_log_dec25.md)
  **91fa49214216fbdc19f27a2f64f049a6bca1aa07**.
* [Running](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [Common](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Matching](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Bilinear](overlap_bilinear_measured_contact_dec27.md)
  **de558f8f22bb2a9fc66af3b17f275a7d124ea5a7**.
* [Modulus](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Trace](overlap_regulator_trace_dec27.md)
  **ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b**.
* [Rot](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Breaking](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Inverse](overlap_division_inverse_dec24.md)
  **f12ef0115a40495304f9fa842698258455c299b8**.
* [Tests](overlap_division_tests_dec24.md)
  **91e6fc7d795a6984db065e1c4855a78dffcd575b**.
* [Linear](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Sizes](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Components](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Conn](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [LocalProducts](overlap_composite_products_dec25.md)
  **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**.
* [Scalar](overlap_division_scalar_dec24.md)
  **ada8435b94c8e452577f8dfbb943ba1707e3d01c**.

## 1. Statement at positive separation

Use the two depths of Common (1). In §§1–5
$N$ denotes the fixed-ratio depth $N_1$ and
$a_N$ the common microscopic spacing. In
particular $\beta_N$ is the same top inverse
coupling in both integrations. Use the mass
coordinates $e_\pm$ for the two entries with
matrices $CP_\pm$ in Bilinear (1).
Use $\mathsf Z_{d,N}$ in that equation on the
mass block and $\mathsf O_N(v;f)$ for its
field in field order with profile $f$ and
reference vector $v$. Let $\omega_{d,N}$ be the
original normalized expectation at period $d$.

In the following estimate $J_N(o;b)$ denotes
the stripped insertion of MassResponse §1 at
the active site $o$, with test $b$ at the actual
shifted argument of the equation. Thus the
unscaled mark is $gJ_N(o;b)$, with $g$ the bare
coupling. Write $\mathsf M_-(o)$ for the literal
centered field $\psi^TCP_-\psi/2$. Let $f,b$
be fixed smooth tests with their prescribed spin
lifts, and $W$ one physical mass field
$\mathsf O_N(v;f')$ with support at positive
distance from that of $f$. A reflected field is
allowed. The supports in this statement are
those of the **actual** microscopic smearing,
with the margin fixed in physical units.

At each fixed sufficiently large selected $d$,
using the original mass and orientation, we have
$$
 \boxed{\displaystyle
 \left|\omega_{d,N}\left(
 a_N\!\sum_{\substack{o\\\mathrm{sites}}} f(a_No)
 \left[gJ_N(o;b)-\frac{4 I_{\rm mass}}{\beta_N}
                b(a_No)\,\mathsf M_-(o)\right] W\right)\right|
                 \le C_{d,f,b,W}\,x_N^{-1/4}.}                    \tag{1}
$$
Here $x_j=x+j\ell$ is the reference inverse
coupling of Running at level $j$ in the first
integration. The same proof gives the difference
of the one-label arrays in units $a_0$ at level
zero before the last integration. The fixed
period constant in (1) is sufficient in the
prescribed order of limits.

## 2. Uniform propagation of a charged pair

Use the real unmarked representation constructed
in MassMatch §§1–3. This keeps the fitted
$\beta_j$ and additional wave $z_j$, all scalar
terms and the exceptional packing. The unmarked
positive-degree remainder $R_j$ has bound
$x_j^{-11/8}$ by MassMatch (4)–(6). We give
the propagation estimate **in this representation**.

Measure one marked increment at a root in units
$a_j$, the spacing at level $j$, using the
norms of Sizes §1 and Tests §1 with cover
exponent two. Retain a larger fixed exponent
before taking support moments. Use either one
test or two tests on the label. The tested
sites are the original arguments or specified
descendants in the cell. Use the supremum over
roots and the translation family with the spin
signs, before evaluating the profiles. A pair
has charge two modulo four. Scalar extractions
vanish by Sizes §2. The linear transfer at
engineering weight three is
$$
            L^{-1}\sum_{\substack{u\ \mathrm{at}\ o\\\mathrm{children}}}
                             T_j G_{j+1}^u,                         \tag{2}
$$
where $T_j$ in Linear (1) includes the actual
unmarked data. Indeed $a_{j+1}=a_j/L$.
The constant reading on the short regular terms
is $P_3^{\rm c}$ of Tests §2. In particular the
part with zero reading, including long and
exceptional terms, costs at most $C_A L^{-9/10}$
in (2) by Tests (3). The constant here is fixed
before $L,h$ for fixed output exponent $A$.
This bound uses the entire zero-reading input
at an assigned child before taking the norm
of its image.

For a comparison with unit signed reading use
the two ordinary mass columns
$\widehat F_j^M+\widehat V_j^M$ of MassMatch
§1 divided by $h^2$ if unit *weighted* readings
are used. In each column keep the indicated
chirality of the bare comparator. Here $V^M$
uses the actual inverse couplings of MassLoop
(3), unlike $V$ in MassResponse (2). Use one
microscopic representative site in the cell
for each column's profile arguments, with the
same lifted choice at translated roots. Denote
the resulting map on weighted coordinates by
$A_j$. At $N$ use the literal raw pair as in
MassMatch §1. At all other levels
$$
      P_3^{\rm c} A_j=1,\qquad \|A_j\|_{A,j}\le C_A .
$$
Indeed the leading estimate is MassMatch (2)
after division by $h^2$, and the correction
there can be made smaller than one by delay.
The finite calibration of the flat readings
is part of that construction. Use the two
tests at the same representative for the
two-argument column.

Write $\alpha_j^M$ for the signed mass increment
in MassLoop (3). On the cover its two single
components have **the same** increment. Integer
charge is preserved through this order by
MassLoop §3. The sum of the two columns has
equal signed pre-subtraction readings there.
Linearity and the absence of a cross reading
give the assertion separately for each. In
particular the constant test in (2) on these
two comparison columns gives the images
$$
 \begin{aligned}
    L^{-1}\sum_{\substack{u\ \mathrm{at}\ o\\\mathrm{children}}}
                      T_j A_{j+1}^u
        &=(1+\alpha_j^M) A_j^o+D_j^o,\\
  \|D_j^o\|_{A,j}&\le C_{L,h}x_{j+1}^{-5/4},\qquad
                |\alpha_j^M|\le C_L/x_{j+1}.                         \tag{3}
 \end{aligned}
$$
The first estimate holds with the variable
tests too. Here and below $D_j^o$ in an error
bound denotes the full difference of the two
listed arrays. For the calculation use MassMatch
(7) **before** mass division, with incoming
$G_{j+1}=0$. All the estimates in §§1–3 there
are on the coefficients of a single ordered pair
and the connected Wick terms, and apply component
by component. Equality of the two *exact* signed
readings on a single column is never required.
Any leakage into the other component is retained
in the difference. For the variable tests the
shift of representatives costs at most
$C a_j/\rho_j\le C L^{-j/10}$ on Tests (1)
in its fixed physical units, with
$\rho_j=L^{-9j/10}$. Take the difference of
the products on the common lift. The two
representatives in this comparison belong to
the same output cell. The bound follows by
their distance times the test Lipschitz bound,
also for a product by telescoping. For this
error only a bounded norm on the comparison
inputs and the first line of Linear (1) are
needed. The resulting geometric term fits
(3) with a constant depending on the fixed
reference scale. We allow that dependence
in the estimates below.

For $j\le t$, the product of the scalar factors
$1+\alpha_l^M$ for $j\le l<t$ lies between
$C^{-1}\beta_t/\beta_j$ and $C\beta_t/\beta_j$
by Running (5)–(7), or Log (3)–(5), and
$\left|\log(1+\alpha_l^M)-\alpha_l^M\right|
 \le C_L x_{l+1}^{-2}$. All factors exceed
$1/2$ by the same delay.

To propagate arbitrary incoming $G_t$ in this
sector, split each $G_j=A_j v_j+G_j^\perp$
using $v_j=P_3^{\rm c}G_j$. The vector is the
same at every root in the translated frames,
by the argument of Inverse §1 on constant
profiles. Apply (3) to the first part and
Tests (3) to the second, then remove the
regenerated reading of the difference using
$A_j P_3^{\rm c}$. Consequently
$$
 \begin{aligned}
 &|v_j-(1+\alpha_j^M)v_{j+1}|+\|G_j^\perp\|_{2,j}\\
 &\qquad\le C_{L,h}x_{j+1}^{-5/4}|v_{j+1}|
             +C_A L^{-9/10}\|G_{j+1}^\perp\|_{2,j+1}.
 \end{aligned}
$$
Choose the last factor below $1/2$. For
$|v_j|+\|G_j^\perp\|$ the multiplier is at
most $1+\alpha_j^M+C_{L,h} x_{j+1}^{-5/4}$.
The extra product after dividing by the
positive scalar factors is bounded by
$\exp(2 C_{L,h}\sum_{\substack{l\ge0\\\mathrm{levels}}}
 x_{l+1}^{-5/4})$. This proves
$$
 \boxed{\displaystyle
            \|G_j\|_{2,j}\le C_{L,h}
               \frac{\beta_t}{\beta_j}\|G_t\|_{2,t}.}              \tag{4}
$$
A general raw input first uses its raw
estimate in (2) for one step. All subsequent
terms are increments of Sizes. We used
the numerical products for the ordinary mass
only within the comparison. No identification
of exact short readings in two different
placements was used.


## 3. The exact comparison at a single step

For the shifted pair take the realizations
$\widehat F_j,\widehat V_j$ of the tensors in
MassResponse (1)–(3) by the rule of MassMatch
§1. Use both profiles on the same representative
as in §2. At $N$ use the actual unscaled raw
mark, with $b$ at the actual shifted argument.
At $j<N$ use the three projected tree jets and
the transported flat $V_j$ including four slots.
Keep the signed lifts, short cut in connected
length, common rectangles and correction to
zero constant reading. Denote this comparison by
$$
          H_j=\widehat F_j+\beta_N^{-1}\widehat V_j .
$$
The correction factor is **frozen** at the top
for this comparison only. In particular $V_N=0$.
Using $\theta$ of MassResponse (3) and a fixed
$\theta<\theta'<1$, we claim
$$
 \begin{aligned}
   \|H_j\|_{A,j}&\le C_{L,h}\theta^{N-j},\\
   L^{-1}\sum_{\substack{u\ \mathrm{at}\ o\\\mathrm{children}}}
                        T_j H_{j+1}^u
       &= H_j^o+\frac{\alpha_j}{\beta_N}
                               A_j^o h^2 e_- + E_j^o,\\
   \|E_j^o\|_{A,j}&\le C_{L,h}(\theta')^{N-j-1}
                                                    x_{j+1}^{-5/4}.
 \end{aligned}                                                     \tag{5}
$$
In contrast to (3), $\alpha_j$ uses **unit**
covariance and the shifted pair of MassResponse.

Here are the estimates for (5).

1. At the bare level the bound on the two ends,
   link derivatives and clover in MassResponse §1
   pays the fixed derivative orders of MassMatch.
   Use Rot §2 with one more derivative for
   $\mathcal X_\nu$. At chain length $n$ the
   placement uses $C(1+n/b_N)$ cover cells and
   polynomially many possible incident sites as
   in Breaking, Lemma 1. For fixed $L,h$ all
   derivative and moment costs are absorbed
   by reducing the chain rate. Keep the original
   regular masks and on failure use the actual
   assigned flag with the value bound. This is
   the fixed-order raw estimate of Sizes §2 and
   MassMatch §2. The replacement of $b$ by its
   value at the root costs at most
   $C(1+n)a_N/\rho_{N-1}$ on the original lifted
   arguments in the first step. Both arguments
   remain recorded until this difference has
   been taken. For a winding chain the same
   Lipschitz estimate follows by lifting along
   the path, or use the full test bound for
   $n$ larger than a fixed fraction of the side.
   The extra first moment is summable. Thus this
   error is bounded by $C_{L,h} L^{-N/10}$ at
   the first output. The analogous shifts at
   later levels cost $C_{L,h}L^{-j/10}$
   times the incoming norm by §2.
2. For the other inputs use MassResponse (3)
   with its two moments and exponential rate.
   Form the regular representatives with
   endpoint transports, then fill the successive
   differences in the Taylor jets by based
   curvatures as in MassMatch §1. This is
   linear in the data. After dividing the
   incoming arrays by $\theta^{N-j-1}$ the
   bounds are the same fixed bounds as there.
   A cut through a fraction of $b_j$ costs
   $C_{L,h}e^{-c_L b_j}$ and on the finite
   torus through a fraction of the side $n_j$
   it costs $C_{L,h}e^{-c_L n_j}$ as in MassTree
   §4. Equivalently take the finite comparisons
   directly by cutting each **cover** tensor at
   that step. Only the short common lifts enter
   the step comparison. Each input error is kept
   as a separate exact increment. No finite
   discrepancy needs propagation by the ideal
   recurrence. This proves the first line of (5).
3. In the normalized step write $y=x_{j+1}$ and
   let $p$ denote the scale polynomial of
   MassMatch §1, satisfying $p y^{-u}\to0$ for
   every $u>0$. Apply its §2 on the common
   chart. There is one marked occurrence and
   its leading flat value is zero. The terms
   through degree two are the stationary jets,
   the flat transfer of $\beta_N^{-1}V_{j+1}$
   and the conditional term
   $\beta_{j+1}^{-1} Q_j$. Indeed the
   contributions of the scalar, wave and
   first unmarked correction with the flat
   mark vanish by MassResponse §2. The
   covariance with the first unmarked link
   variation is in $Q_j$, including its
   four-slot part. A derivative on a smearing,
   on the stationary field or on the reference
   is included in the projected jets, just as
   for the mass in MassMatch. The positive
   orders of the representative of $V_{j+1}$
   cost $p y^{-1/2}$ times its prefactor,
   which is at most $C/y$. Through six
   normalized derivatives the remainder on the
   chart is bounded by $p y^{-3/2}$, by the
   Taylor and graded estimates in MassMatch §2.
   These estimates require the bounded higher
   derivatives on the mark, supplied in items
   1–2. Short profile failures and mask changes
   use the same compulsory flag estimates,
   with a temporary radius $y^{-2}$ on the
   normalized mark, cancelled by linearity.
   Retain every difference of masks, all failed
   tests and all long tails as in Components §5.
   Thus the bound includes exceptional
   increments. The change from the unmarked
   comparison to the actual fitted arrays costs
   $p y^{-11/8}+p y^{-3/2}$ by MassMatch
   (4)–(7). No gauge or wave fit has been
   varied. All these estimates multiply
   $\theta^{N-j-1}$ on undoing the division.
4. The change of the coefficient in front of
   $Q_j$ costs at most
   $C_L(N-j-1)y^{-2}\theta^{N-j-1}$ by
   the inverse increment bound following Log (3)
   and MassResponse (3), since the
   fitted inverse coupling increments are
   bounded and $\beta_l\ge c x_l$.
   Now (2) of MassResponse applies exactly
   to the two flat terms. Replace the
   transported flat comparator it gives by
   $A_j h^2 e_-$. The error in the comparator
   is at most $p y^{-1/2}$ by MassMatch §1,
   including $\widehat V_j^M$. Its coefficient
   is bounded by $C_L\theta^{N-j-1}/\beta_N$.
   Use $p y^{-11/8}\le C_{L,h}y^{-5/4}$
   and absorb the age factor by $\theta'$.
   This proves (5).

## 4. Removing the whole induced mass

Use the actual bare difference in (1) as
input. For its comparison at level $j$ take
$H_j+A_j h^2 e_- b_j^{M}$, where the scalar
coefficient is
$$
 b_j^{M}
       =\frac1{\beta_N}
          \left(\sum_{\substack{j\le l<N\\\mathrm{levels}}}
                       \alpha_l-4 I_{\rm mass}\right),\qquad
             |b_j^{M}|\le C_L\theta^{N-j}/\beta_N .                \tag{6}
$$
The bound is MassResponse (8), with the empty
sum at $N$ allowed. This subtraction is an
identity **for estimating the specified difference**,
with no change to either bare field.
The comparison equals the input at $N$. In
one step the coefficient from (5) cancels
$b_j^M-b_{j+1}^M$. In addition to $E_j$ the
only remaining errors are
$$
     \big(\alpha_j^M A_j+D_j\big)h^2 e_- b_{j+1}^M .
$$
By (3) and (6) they fit the last bound of (5).
Propagate each of these errors by (4), keeping
the assigned unmarked representation. The
difference between the exact image and the
comparison at level $j$ has norm bounded by
$$
 \begin{aligned}
     C_{L,h}\!\!\sum_{\substack{j\le l<N\\\mathrm{levels}}}
      \frac{\beta_l}{\beta_j}(\theta')^{N-l-1}
                             x_{l+1}^{-5/4}
            &\le \frac{C'_{L,h}}{\beta_j} x_N^{-1/4}.              \tag{7}
 \end{aligned}
$$
In fact $x_N/x_{l+1}\le 1+\ell(N-l-1)/x$.
The resulting power $1/4$ of the right side
is summable against $(\theta')^{N-l-1}$.
Thus the actual input difference, at any
level $j$ in units $a_j$, admits a sum of
increments of total rooted norm at most
$$
       C_{L,h}\left(\theta^{N-j}
                              +\frac{x_N^{-1/4}}{\beta_j}\right).
                                                                    \tag{8}
$$
This also bounds the pieces before taking the
sum of marks used at the next step. The part
with a prescribed comparison has the bound
from (5)–(6). Each previous error propagates
as its two pieces in §2, with summable norm
as in (7). For $W$ the corresponding bound is
$C_{d,W}/\beta_j$ by (4), since its literal
bare coefficient in units $a_N$ is bounded
by $C_{d,W}/\beta_N$ by Bilinear (9)–(10).
All these statements use positive norms after
the signed differences on common supports.


## 5. The second insertion and division

Take two even labels with square zero,
one for the indicated difference and one
for $W$. Their bare mixed increment in the
exponent is zero. Indeed there is just the
product of the two bare field factors. This
also holds on the fixed-ratio history, by
Matching (1)–(2) on the same microscopic
law. In particular no comparison of separately
normalized densities is made.

At subsequent steps the mixed increment has
the linear propagation of Conn (2) and the
bilinear term of Conn (3) on the two singleton
inputs, with their respective coefficients
$a_{j+1}$ put back. The same is true of the
scalar born at a step. To see that (8) is
available for these bounds, use the following
order of operations.

* Split a singleton into the comparison and
  its difference additively in the regular
  exponent and in every packing coefficient.
  The sign and the assigned sets are those
  of the original increment. Do the same for
  the split along the two comparison columns
  in §2. This does not change any coefficient
  at the input, including the coefficient of
  the product of the two labels.
* In the step keep the summands distinguished
  up to the common chart and the placement
  of the output. A change of masks on one
  summand keeps the indicator difference on
  the original domains in the additional
  exponential of Components §5. Reexpand
  that exponential through the full two labels,
  including its product with a change carrying
  the other label. In the packing do the
  restoration on the actual assigned sets
  with the original negative tests. The linear
  terms give exactly the one-label procedure
  used above. A new mixed term has either
  one mixed input or both singleton inputs.
  The latter terms have the rooted majorant
  of Conn §3. In that proof multiply the
  two input families by separate small radii
  before the changes. The hit sums for the
  comparison lists, including the terms on
  their enlarged masks, are bounded by the
  costs used in (5)–(8) **before** the current
  step, times a scale polynomial. The number
  of input error pieces costs nothing beyond
  their summed norms since each label occurs
  once. The changes on a common chart that
  simply add and subtract the same array cost
  nothing. Only changes of masks use the
  extra exponential. All of them are bounded
  by the same rescaled two tree sums. Cancel
  both radii in the mixed coefficient. This
  gives Conn (3) with a possibly enlarged
  scale polynomial. There is no new radius
  or smallness assumption on the physical
  normalization of either field.

Evaluate on the fixed profiles, of separation
$\delta>0$ between $f$ and $f'$. Every nonzero
mixed output, including a scalar, contains
cells meeting both supports. All replacements
of representatives kept the original arguments
or descendants of the same output cell. Thus
the support statement of Tests §1 applies
also to the differences in (5). Give up
two units of the output cover exponent as
in LocalProducts (13). The bilinear birth
at level $j$ costs at most
$$
  C_{d,f,b,W}\,p_j a_{j+1}^2
     \left(\theta^{N-j-1}
                   +\frac{x_N^{-1/4}}{\beta_{j+1}}\right)
          \frac1{\beta_{j+1}}\exp(-c_\delta L^{19j/20})            \tag{9}
$$
per root. Here $p_j$ is the polynomial of
Conn §2 after the fixed enlargements. Increasing
the constant covers the finitely many coarsest
levels. The gain in (9) is from the distance
of the two profiles at the **birth** of the
connected term. No distance of an intermediate
pair of spin slots is required.

By Conn (2) the subsequent mixed propagation,
including further scalar extractions, costs
at most $C_L^{j+1}$ times (9) with a possibly
larger $C_L>1$. For the spatial sums there
are at most $C_d L^{4j}$ roots at any of these
levels. To bound the sum use
$x_N\le x_{j+1}(1+\ell(N-j-1)/x)$, so
$\theta^{N-j-1}\le C x_N^{-1/4}x_{j+1}^{1/4}$.
The remaining level sum converges by (9).
It gives total cost $C_{d,f,b,W}x_N^{-1/4}$
for all mixed increments and scalars used
at level zero. The product of separate
singleton increments at level zero obeys
the same bound by (8). Use Scalar §4, (7)
at that level, extracting just the two
labels. The absolute unmarked bound and
the inverse integrated vacuum in those
units cost a fixed $C_d$. In particular
no conditional vacuum is inverted. This
proves (1).

## 6. Physical coefficient

Restore the increasing schedule's current
multiplier $Z_N$, weights $h_N,t_N$ and
$d_N=g\sqrt{a_N}Z_N/(h_N t_N)$ in MassIntegral
§1. The normalized equation coefficient of
$Z_N\mathcal E_2$ in the stated extraction
is the expectation of the left mark of (1)
times $d_N/2$, before subtraction of the
comparator. Hence it differs by at most
$C_{d,f,b,W}|d_N| x_N^{-1/4}$ from
$$
 \omega_{d,N}\left(
     \mathsf O_N\left(2d_N I_{\rm mass}
                  (\beta_N\mathsf Z_{d,N})^{-1}e_-\,;fb\right)
                                      W\right).                   \tag{10}
$$
By Bilinear (10) the matrix inside the inverse
converges to $\mathsf Y_d$, and those limits
converge to an invertible $\mathsf Y$. The
common factor $d_N$ is positive with the
choice $k_1>0$ of Modulus. If $a$ denotes the
translation coefficient and $\kappa$ the
matching constant of Modulus (1), then
$$
 \lim_d\lim_N
  \frac{|\kappa|}{\sqrt a}\,
         2 d_N I_{\rm mass}(\beta_N\mathsf Z_{d,N})^{-1}e_-
               = I_{\rm mass}\,\mathsf Y^{-1} e_-\ne0.             \tag{11}
$$
This uses the modulus conversion in that
formula. A separate current phase, if used
in the physical current, multiplies both
sides. The factor four in MassResponse (8)
and the divisor two in the shifted row are
both needed here. The collar shifts the
inverse bare coupling by the fixed amount
of Trace §1 and leaves the limit in (11)
unchanged.

To detect this coefficient choose $fb$ to
be the positive-side profile of Matching §3
with $b=1$ on its support in a short lifted
chart, vanishing before the reflection plane.
Use the reflected mass field with reference
vector $\mathsf Y^{-1}e_-$ and that same
profile before reflection. The two fields are
even, so their order can be reversed. In
the limit (11) the scalar result is
$$
       I_{\rm mass}
        (\mathsf Y^{-1}e_-)^\dagger G^2
                               (\mathsf Y^{-1}e_-)>0,              \tag{12}
$$
where $G^2$ is the limiting reflected matrix
of the increasing schedule in Matching (5)
restricted to the mass block. This is a
single fixed separated test. Positivity uses
Matching §3 and MassIntegral (9). It is not
a positivity assertion for all finite
regulator functionals.

This comparison concerns a single equation
shift and a separated physical mass detector.
It uses no unproved estimate on the first
step of an increasing-ratio expansion, and
makes no estimate on a product of two raw
breaking rows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
