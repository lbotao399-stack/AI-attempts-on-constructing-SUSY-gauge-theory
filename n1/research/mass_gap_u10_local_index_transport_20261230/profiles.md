# Two marked profiles and one ordinary mass background

Here is the source estimate used in [Spatial](spatial.md).
We specify its additional assumptions. See
[the fixed spatial calculation, §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source39_20261230/U13/U13-actual-smooth-spatial-axial-connected-quadratic-shell-pressure-source-dec30.md)
and [the zero-mass moving calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source59_20261230/U13/U13-actual-moving-spatial-quadratic-partition-massless-opposite-far-inverse-density-dec30.md).
We need the moving estimate in a **positive ordinary
mass background**, including possible changes of the
ratio. Only two profiles at a time are needed.

## 1. Actual operations needed

Fix $0<\epsilon<1$. Use $0<\eta<\min(1/40,\epsilon/10)$.
Take the estimates of [Disk](disk.md) with $\delta=\eta$,
reserving a fixed smaller radius for evaluating the
ordinary mass at $m/a\le\kappa_{\rm probe}/\beta_N$.
The proof there works unchanged with this smaller
exponent under the corresponding delays. Include the
following constants among those delayed. Write
$L_i=a_{i-1}/a_i\ge3$, $V_i=(d/a_i)^4$ and assume
$x_i\asymp 1+\log(d/a_i)$ with a fixed positive
increment lower bound, and $L_i\le C x_i^\eta$.
Use marks with their proof radius $r_N=c/\beta_N$,
so the bound for a single homogeneous mark at $i$ is
$$
 h_i=C c\,a_i x_i^{-1+\eta}.
$$
Constants may depend on $\eta$. A fixed lower level
$s$ can be increased before choosing $c$.

Here are sufficient per-step hypotheses in the
[original connected norms](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_division_connected_dec24.md).
They are needed on the generated arrays with the
actual field, orientation, supports, paths, occupancy,
chosen packing entries and failed-test companions.
Use the genuine two chiral pair columns of
[Probe §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_window_probe_dec28.md).
Each extra marked pair carries a commuting square-zero
name. It acts linearly in its assigned scalar profile.
At the microscopic input it is anchored at its actual
site. Keep coefficients of degree at most one in
**each** extra name. Other ordinary mass orders are
unrestricted.

* With one distinguished name the output root is the
  parent of the input root carrying that name. When
  both names are in one input choose the first of
  them as the designated root. Use the same linear
  operations, masks and choices of output support
  for all profiles. The norm on a single rooted
  lineage is the supremum over roots of the sum of
  absolute costs there. Distinct microscopic
  positions inside one already combined homogeneous
  column need not have independent absolute bounds.
  Exact recentering at each parent uses linearity
  before the next norm.
* The linear map at the ordinary background for one
  marked input, including its numerical output, has
  rough norm $M_i\le L_i^{6/5}$ at the step $i\to i-1$,
  with $M_i/L_i\le C x_i^\eta$. This bound also applies
  after the two names have met. The output of the
  first operation in which the two names meet has
  norm at most $C x_i^\eta$ times the product of
  the two input norms. Here include the *fixed*
  cover polynomial for moving both roots to a common
  anchor, through degree four in their displacement
  in parent units. Concretely a displacement is at
  most $C a_{i-1}(1+b_i)(1+n)$ with $n$ the joined
  cover number and $b_i$ the cover radius in native
  units. Use the spare support exponent for powers of
  $1+n$ and the delay for the fixed powers of $1+b_i$.
  The majorant is applied locally to each joined term,
  including the output anchor multiplicity.
* At the fixed terminal level the two derivatives of
  the residual logarithm act boundedly on either one
  double-mark input or two single-mark inputs, in the
  terminal norms of [Disk §3](disk.md). This follows
  from the stated fixed absolute evaluation with the
  two extra names by the usual quotient formula, since
  the compensated vacuum is bounded away from zero.

For clarity the rough bounds in the second item use
the same [Local](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_joint_schedule_local_dec26.md)
and [Products (7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
inputs as Disk, with these designated roots and their
placement costs. In the arity sum a single designated
input gives a factor at most $q$, two give at most
$q(q-1)$. The remaining inputs have total cost
$O(h_i)$. With $p$ the nonlinear multiplier there,
the extra terms in the first bound cost $O(p h_i)$
and the whole bilinear bound is $O(p)$ by summing at
$p\,O(h_i)<1/2$. Include the fixed placement factors
in the subpower allowance. This explains the required
slack on the actual unmarked and marked operations.
A matrix locality estimate for a single configuration
would not suffice.

For the constant axial profile the part without ordinary
mass marks is bounded by the two homogeneous columns
before taking their difference. The part with ordinary
marks has linear propagation $M_i$ and forcing at
most $C x_i^\eta h_i^2$. Indeed every first attachment
to a homogeneous axial line needs at least one more
marked input, in this case an ordinary mass occurrence.
Thus its norm at $i$ is at most $C x_i^\eta h_i^2$
by induction from the raw end. In this induction the
homogeneous ratio is bounded by
$(x_i/x_{i-1})^\eta L_i^{-4/5}$, bounded away from one
after delay since $x_i/x_{i-1}\to1$. Use this last
schedule requirement also below. Enlarging the constant
of $h_i$ gives the single-mark bound at the positive
background. This reasoning does not differentiate two
different fitted measures.

Numerical emissions are kept in the exponent. They do
not feed another marked step. For the logarithm a
single-mark scalar cannot later meet a second mark.
After a first double-mark output at level $j$ the
total further price in numerical outputs and the
terminal logarithm is at most a constant times $V_j$
times that per-anchor norm. This follows by the geometric
ratio $M_i/L_i^4\le L_i^{-14/5}$.

## 2. Before the two marks meet

Let $A_i^o[f]$ be the single-mark entry at its assigned
root $o$, before emitting a scalar. For a profile in a
descendant cell use the actual lift relative to $x_o$,
the physical location of $o$. Let $T_{i,\mu}^o$ be the
entry for $f(x)=x_\mu-(x_o)_\mu$ there. This definition
only uses assigned descendants, regardless of the full
determining support of the operations. At the bare end
$T_{N,\mu}=0$. For any smooth periodic $f$ we have
$$
 \begin{aligned}
 A_i^o[f]&=f(x_o)A_i^o[1]
           +\sum_\mu\partial_\mu f(x_o)T_{i,\mu}^o
           +R_i^o[f],\\
 \|T_{i,\mu}\|&\le C x_i^\eta h_i a_i,\qquad
 \|R_i[f]\|\le C x_i^{2\eta}
                     h_i a_i^2\|D^2f\|_\infty .
 \end{aligned}                                             \tag{60}
$$
For a child $u$ the input for its parent's affine entry
is precisely $T_{i,\mu}^u+(x_u-x_o)_\mu A_i^u[1]$.
Each displacement has size at most $C a_{i-1}$. The
induction in the affine bound has homogeneous ratio at
most $(x_i/x_{i-1})^\eta L_i^{-4/5}$ and normalized
forcing bounded by $C(M_i/L_i)/x_{i-1}^\eta$. For the
remainder subtract the Taylor formulas at the two
roots before taking any norm. Besides $R_i^u[f]$ the
inputs are bounded by a constant times
$$
 \|D^2 f\|_\infty
 (a_{i-1}^2 h_i+a_{i-1}x_i^\eta h_i a_i).
$$
Apply $M_i$ as before. The normalized homogeneous
ratio is at most $(x_i/x_{i-1})^{2\eta} L_i^{-9/5}$
and the forcing is bounded. This proves (60).
The profiles are inserted at their actual microscopic
anchors. In particular the proof uses no small bound on
the high derivatives of a moving sine.

## 3. The first operation with both names

Take periodic $c_0,s_0$ with $c_0^2+s_0^2=1$,
derivatives of order one bounded by $C/\ell$ and
of order two by $C/\ell^2$. We compare the evaluations
on $(1,1)$ and the sum on $(c_0,c_0),(s_0,s_0)$.
For $\ell<a_s$ let $j$ be the coarsest index with
$a_j\le\ell$, so $a_{j-1}>\ell$ and $x_j\asymp X_\ell$.
For $\ell\ge a_s$ take $j=s$. In this last case the
bounded constants can depend on $s,d$.

For $i>j$ translate (60) at both incoming roots to
one common output point $y$. The affine vectors
become $T_{i,\mu}^o+(x_o-y)_\mu A_i^o[1]$. The new
remainder has bound
$$
 C x_i^{2\eta} h_i (a_i+|x_o-y|)^2/\ell^2.
$$
Use a lift along the joined paths, including all
windings. The operation is bilinear after fixing the
ordinary inputs. The homogeneous product cancels by
$c_0^2+s_0^2=1$, the two linear terms by
$c_0\nabla c_0+s_0\nabla s_0=0$ at $y$. The remaining
terms each have at least two powers of the length
ratio, including terms with a remainder. Higher powers
of $a_{i-1}/\ell$ can be dropped since $a_{i-1}\le\ell$.
The true displacement costs through degree four are
included in §1. Thus the absolute cost of the difference
per parent is bounded by
$$
 C x_i^{5\eta}h_i^2 (a_{i-1}/\ell)^2 .
$$
The post-meeting bound of §1 and $V_{i-1}=d^4/a_{i-1}^4$
give the total contribution at the proof radii at most
$$
 C\ell^{-2}\sum_{i>j} x_i^{-2+7\eta}
       \le C_\eta\ell^{-2} x_j^{-1+7\eta}.                \tag{61}
$$
The last estimate uses the fixed positive spacing of
the $x_i$. The comparison is of **connected** numerical
emissions with their masks. There is no factorization
of the two spatial observables in the original law.

## 4. Coarser than the chosen length

By (60) at $j$, the three individual columns are bounded
by $C x_j^{2\eta} h_j$. Use the rough linear estimate
on each from this point on, without moving profiles.
At $s\le i\le j$ their norms are bounded by
$$
 C x_j^{2\eta} h_j (a_i/a_j)^{6/5}.
$$
Take absolute values separately for the three tests.
The total of all first meetings at $i\to i-1$ with
$i\le j$ and the terminal cost of two still separate
names is bounded by
$$
 \begin{aligned}
 &C x_j^{5\eta}h_j^2
       \sum_{i=s}^j V_i (a_i/a_j)^{12/5}\\
 &\qquad\le C x_j^{-2+7\eta} a_j^{-2}
       \le C_{s,d} \ell^{-2} x_j^{-2+9\eta}.
 \end{aligned}                                             \tag{62}
$$
Here $V_{i-1}\le V_i$ and
$\sum_{i=s}^j(a_j/a_i)^{8/5}$ is bounded geometrically.
When $j>s$, $\ell/a_j\le L_j\le C x_j^\eta$. For $j=s$
use $\ell\le d$. The terminal bound is for the derivative
of the actual residual logarithm, including subtraction
of the product of first derivatives. If the single-mark
majorants become large, shrink both proof radii by a
common factor for this finite calculation. The
coefficients with both names scale exactly by its
square, and undoing it at the end cancels this factor.
It never changes the ordinary positive mass argument.

Divide (61)–(62) by $r_N^2$. With the given choice of
$\eta$ this proves the estimate used in (59),
$$
 \left|H(1,1)-H(c_0,c_0)-H(s_0,s_0)\right|
 \le C_{\epsilon,d}\beta_N^2\ell^{-2} X_\ell^{-1+\epsilon}.
                                                               \tag{63}
$$
It includes the continuous range $a_N\le\ell\le d$,
with constants for the chosen margins. The calculation
is valid when the stipulated trajectory supplies the
marked estimates at every step used. In particular
uniformity in an increasing schedule is not inferred
from the fixed-plateau conclusion alone.
