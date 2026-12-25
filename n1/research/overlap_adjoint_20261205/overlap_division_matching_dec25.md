# A summable comparison of two levels of current insertion including their collisions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [birth (1)–(3)](overlap_division_birth_dec25.md)
through **9101b013416f51a9bb6988364163e365df69ed61**.
This compares two different sets of inverse
matrices and local subtractions, using the same
actual history and fixed physical readings at
zero. The comparison is in the **integrated**
functional. It will also specify what is
obtained on adjoining the observed noisy sources.

## 1. Contraction with the reading kept fixed

Fix $1\le t<N$. In [inverse](overlap_division_inverse_dec24.md),
[tests](overlap_division_tests_dec24.md),
[collision](overlap_division_collision_dec24.md)
and [scalar](overlap_division_scalar_dec24.md)
use a tilde for the construction starting at
$t$ and no tilde for the one starting at $N$.
Write $\Delta$ for their difference (tilde
minus original). Levels $j\le t-1$ have the
same unmarked background and the same kind
of output arrays. Use common support records,
test sites and linear prescriptions as in
inverse §1 and birth §3. In particular a
term from just one construction has a zero
coefficient in the other. For $j<t-1$ both
input and output of the step $j+1\to j$
are of this common kind. Taylor subtractions,
including the choice of lift in scalar §2,
are linear on a given scalar record.
Choose the cover reserves once also for
differences. Put
$$
        \omega_j=L^{-(t-1-j)/20}\qquad(0\le j<t).
$$
Use unweighted orientation operator norms
on the columns $D_j$ with their physical
test norms, and entry norms including all
output supports as in tests (5). At $t-1$
each column is bounded and
$P_w^{\rm c}\Delta D_{t-1}=0$. We claim
$$
 \begin{aligned}
     \|\Delta D_j\|&\le C\omega_j                       &&(j<t),\\
     L^w\|\Delta M_j\|&\le C L^{-\nu}\omega_{j+1},\qquad
     \|\Delta(M_j^{-1})\|\le C L^{w+2/100-\nu}\omega_{j+1}
                                                        &&(j<t-1).
 \end{aligned}                                                       \tag{1}
$$
This includes both the one- and two-argument
columns. For $M_j$ one can use either
applicable column on constant tests. Indeed
a column at a child acts only in its child
cell. Constant tests there give exactly
the numerical column in inverse (1), also
when its link arguments extend outside the
cell. Compute the reading of the averaged
difference of the transported columns.
The full averaged difference, before the
reading, has norm at most
$C L^{-w-\nu}\|\Delta D_{j+1}\|$ by tests
(3), since $P_w^{\rm c}\Delta D_{j+1}=0$
at every child. The reading has fixed
bounded norm. For the change of inverse
use $-\widetilde M_j^{-1}\Delta M_j M_j^{-1}$.
For the normalized column difference use
$$
   \Delta D_j=
       \left(L^{-4}
         \sum_{\substack{u\ {\rm at}\ o\\\mathrm{children}}}
                  T_j\Delta D_{j+1}^u
                      -D_j^o\Delta M_j\right)\widetilde M_j^{-1}     \tag{2}
$$
at each parent $o$. Thus it costs at most
$C L^{-\nu+1/100}\|\Delta D_{j+1}\|$,
and has zero reading again. Fixed constants
in this multiplier precede $L,h$ as in
tests (5). Take $L$ large. This proves (1).

With $C_{j,0}$ of inverse §3, telescope the
ordered products from the common reference
at zero. Each difference replaces one factor
$M_i^{-1}$, $0\le i<j$, in its original
position. Equations (1) and inverse (2) give
$$
 \begin{aligned}
 \|\Delta C_{j,0}\|&\le C L^{(w+1/100)j}
                   L^{1/100-\nu}
          \sum_{\substack{0\le i<j\\\mathrm{levels}}}
                         \omega_{i+1}
        \le C' L^{(w+1/100)j}\omega_j,\\
 |\Delta J_j|_j&\le C r L^{-9j/100}\omega_j,\qquad j<t .             \tag{3}
 \end{aligned}
$$
For the sum use $\omega_{i+1}/\omega_j=
L^{-(j-1-i)/20}$. The second line uses (1)
and the physical cell volume as in collision
(3). No condition number for a full product
of matrices appears.

## 2. Two directions of the degree-two comparison

Use the radii $r_{j,l}=r q_l L^{2j/5}$ and
$\gamma=1/25$ of collision. The following
constants may depend on the chosen $L,h,x,n_0$.
At $j=t-1$ use the sum of the two bounds in
collision (5) for $\Delta Q_j,\Delta z_j$.
For $j<t-1$, the difference of the first
two expressions of collision (4) costs
at most
$$
     C L^{-3/10}|\Delta Q_{j+1}|_{j+1}
                 +C' r^2 L^{-17j/100}\omega_{j+1}.                 \tag{4}
$$
Here we include the projection and atomic
subtraction using the old bounded $D_j$.
Indeed the even difference of the $Q$'s
has zero constant reading root by root and
the odd difference needs no gain. For the
quadratic forcing polarize as in connected
(3) and use (3) above on one input. The
extra change of column in the last line
of collision (4) costs
$C\omega_j|\widetilde z_j|_j$.
Consequently
$$
          |\Delta Q_j|_j+|\Delta z_j|_j
                   \le C_2 r^2 L^{-2\gamma j}\omega_j .             \tag{5}
$$
For the induction one uses
$C L^{-3/10-2\gamma+1/20}\le1/2$
before choosing $C_2$.

For the reversed recursion start at zero
with $\Delta v_0^o=0$. By collision (6)
and (1), now for $w=3$,
$$
 \begin{aligned}
   |\Delta v_{j+1}|_{j+1}
    &\le L^{-19/100}(|\Delta v_j|_j+|\Delta z_j|_j)\\
    &\quad + C L^{-4+4/5+3+2/100-\nu}\omega_{j+1}
                        (|v_j|_j+|z_j|_j).
 \end{aligned}                                                       \tag{6}
$$
This is valid through $j=t-2$. Use (5) and
collision (5),(8). The induction multiplier
is $L^{-19/100+2\gamma-1/20}<1$, because
the comparison weight increases in this
direction. Together with collision (9)
and (1) it gives
$$
        |\Delta v_j|_j+|\Delta H_j|_j
                \le C_H r^2 L^{-2\gamma j}\omega_j,\quad j<t.       \tag{7}
$$
The change of the explicit quadratic
counterterm at the new birth has thereby
been included. There is no identity between
the two bare counterterms.

## 3. The full nonlinear difference

By [connected (3)](overlap_division_connected_dec24.md)
and collision (2),(11), reducing $r$ by a
fixed factor, the difference of either nonlinear
map at the two inputs has bound
$$
       C r L^{-3j/100}\,|\Delta G_{j+1}|_{j+1}                       \tag{8}
$$
in the output norm for $j<t-1$. Indeed
telescope one marked occurrence at a time
and sum $k p_j^{k-1} d^{k-1}$ with
$d=\max(|G_{j+1}|_{j+1},|\widetilde G_{j+1}|_{j+1})$,
$p_j d\le1/4$, over occurrence counts $k\ge2$.
There is no factor counting source labels.
Use (3),(7) for the two lower degrees in
(8). The linear multiplier on the remaining
degrees is at most $C L^{-1/5}$. Starting
at $t-1$ with the two bounds in collision
(11), this proves
$$
            |\Delta R_j|_j\le C_R' r^2 L^{-\gamma j}\omega_j,
            \qquad j<t .                                            \tag{9}
$$
Explicitly the multiplier on the inductive
constant is at most
$(C L^{-1/5}+C' r)L^{1/20-\gamma}$.
Take $L$ large for the first term, then
$r$ small for the second. The forcing
from (8) on (3),(7) divided by
$r^2 L^{-\gamma j}\omega_j$ is bounded
by a fixed constant using
$\omega_{j+1}/\omega_j=L^{1/20}$.
These choices are independent of $N,t$
and the period.

For the scalar maps in (1) of scalar we get
$$
        |[\Delta W_j]_{\ge2}|_j
                  \le C r^2 L^{-\gamma j}\omega_j,\quad j<t .      \tag{10}
$$
For $j<t-1$ apply the linear bound to (7),(9)
and (8) to the full marked array. For $t-1$
use the two individual bounds. The
degree-one scalar is subtracted completely
in both cases. Formula (3) of scalar is
the same linear operation on the profile
functional of an entry in either array.
Apply scalar (4)–(5) to their **difference**.
On the remaining levels $j\ge t$ only the
microscopic construction contributes. If
$W^{\rm rem}$ denotes the total scalar in
addition to the vacuum after the indicated
counterterms, then
$$
 \begin{aligned}
 \|\Delta W^{\rm rem}\|_{\rm phys}
 &\le C_B r^2\left(
      \sum_{\substack{0\le j<t\\\mathrm{common\ steps}}}
                             L^{-11j/25}\omega_j+
      \sum_{\substack{t\le j<N\\\mathrm{higher\ steps}}}
                             L^{-11j/25}\right)
       \le C'_B r^2 L^{-(t-1)/20}.                                  \tag{11}
 \end{aligned}
$$
The common series uses $11/25-1/20>0$.
Using a different center for two lower
subtractions without estimating the change
would not justify this difference estimate.

## 4. Physical comparison and the order of limits

In the two terminal densities the unmarked
parameters, reference, integration and
denominator are identical. In the difference
of exponentials integrate the derivative
along the straight line in the marked
coefficients. In the disjoint packing use
the difference of one entry at a time.
For the undifferenced entries use the
absolute exponential and packing estimates
of scalar §4, also for convex combinations.
For the required difference use (3),(7),(9)
at zero with a sum over $V_0$ roots. Use
(11) for the scalar exponential. Dividing
by the **same** actual integrated vacuum
as in scalar (7) yields
$$
 \boxed{\displaystyle
     \|F_t-F_N\|_{\rm phys}
       \le C_B r (1+V_0)e^{C_B(1+w_0)V_0}
                                     L^{-(t-1)/20}.}                \tag{12}
$$
This comparison applies to the full joint
list of currents and bilinears with the
centered prescription and their scalar and
quadratic contact coefficients. It is
uniform in the number of these labels.
The functional $F_N$ here has the original
unmasked centered microscopic clover and
the determined inverse matrices. The choice
of test profiles remains that of scalar §1.

Now take $t=t(N)$ from [combined (1)](overlap_division_combined_dec25.md).
Require in addition to combined (2) that
$$
       (1+V_0)e^{C_B(1+w_0)V_0}\le L^{(t-1)/40}.
$$
This is possible at every fixed period and
simultaneously on the earlier retained periods
at each stage of the diagonal choice, since
$t(N)\to\infty$. Use a common increasing
sequence of test boxes if needed, and retain
a subsequence with strictly increasing $t$.
Then [birth (3)](overlap_division_birth_dec25.md),
[forest (2)](overlap_division_forest_dec25.md)
and (12) give
$$
 \boxed{\displaystyle
   \|F_{t(N)}^{\rm joint}-H_J F_N\|_{\rm phys,r}
       \le C_R a^\varepsilon+
                     C_B A_R r L^{-(t(N)-1)/40}.}                  \tag{13}
$$
For $t(N)\ge T$ on this subsequence the
second tail sums to at most
$C_B A_R r L^{-(T-1)/40}/(1-L^{-1/40})$.
The first tail sums from $N\ge n$ to at most
$C_R n_0^{-\varepsilon}L^{-\varepsilon n}/
 (1-L^{-\varepsilon})$. No convergence
rate of $F_N$ itself has been assumed.

Thus a common prescription for the joint
experiment is to use local shrinking stencils
of birth §1 with the exact centered contacts,
and to retain the actual elementary laws.
Its restriction without elementary sources
agrees with the centered microscopic current
functional to the summable accuracy (12).
Equation (13) uses **this** joint experiment.
It does not bound the result of replacing
$t(N)$ by $N$ *inside* the mixed experiment
at finite cutoff. In particular (12) is not
an estimate in variation against arbitrary
functions of the microscopic links. The
factor multiplying $H_J$ still needs a
uniform estimate as the periods increase.
No Ward normalization is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
