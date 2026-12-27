# Two separated low fields at a moving resolution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E11, E12.2, E13.2, D06.2 and D08.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **232d38767ed2b5d65f395c4dae0afffce25257f7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§7–16, 48, 118–120 and 125–127 with
the hypotheses of the cited estimates. Use
the second integration in Common. Keep
the four-axis antiperiodic adjoint Majorana
field, periodic fundamental links, zero
center background, mass zero, smooth
collar, original bare Ward fit and the
complete undivided source polynomial.

* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Integration (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns (1)–(10)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits §§1–4](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (2)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Reflection §§3–5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Ratio §§3–5](overlap_schedule_ratio_dec26.md)
  **da2614105c391e79be4e5a213805338f0ff91923**.
* [Short distance §§1–3](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Physical stencils §§1–2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Fields (3)–(5)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Volume (6)](overlap_antiperiodic_volume_dec25.md)
  **d0b834d5678f515f8feec873a7cf4d8c76e14f85**.

## 1. The two tests

Take either weight $w=3$ or $w=7/2$.
These are the lowest positive weights of
the respective parities. Test two fields of
this same weight, with arbitrary unit vectors
in the six or twenty-four coordinates of
Physical stencils (3). At level $q$ use
the column $D_q^{(w)}$ itself, as in Short
distance (2). Thus at finer levels $l$,
including the physical start $N$, the
array before scalar extraction is
$$
             D_l^{(w)}\mathcal L_{l,q}v .                           \tag{1}
$$
Here and below a column acts on the profile.
Use Columns (7) restricted to this weight,
so there are no lower components or profile
derivatives in the coefficient vector.
In the physical coordinates of Products
(1)–(3) the vector is obtained by undoing
(1) there on $a_0^{-4}\mathcal L_{q,0}^{-1}v$.
For each fixed $q$ this conversion and its
inverse are bounded independently of depth
and period by Columns (5)–(7).
Keep every singleton scalar subtraction.

Use $f((x-z)/a_q)$ and $g((x-z)/a_q)$
on the same lift, with smooth profiles
of bounded norms supported in the unit
ball at a fixed positive distance from
each other. Work on periods $d=3^i\ge3$
and use all large $q$ with $q<t<N$.
All estimates are independent of $z$
with the prescribed changes of spin frame.
Write $w_{\{1,2\}}$ for the sum of all
scalars extracted from the **joint**
coefficient of the logarithm, in field
order. There is no joint subtraction on
these profiles. Use a tilde if the
starting level is replaced by $t$, with
the regular stencils of Physical stencils
§2 in the formal slots, with their good
tests, and the columns rebuilt to give
the same readings at $q$. Keep the
actual unmarked calculation throughout.
Only $N$ is a physical start.

We prove with $p_q=\exp(C(1+\log\log x_q)^3)$,
where $C$ may increase finitely often,
$$
 \begin{split}
 |w_{\{1,2\}}|+|\widetilde w_{\{1,2\}}|&\le p_q,\\
 |w_{\{1,2\}}-\widetilde w_{\{1,2\}}|
               &\le p_q M_{q,t}^{-1/40},\\
 \left|\omega_d^{\rm c}(1,2)-\lim_N w_{\{1,2\}}\right|
               &\le p_q M_{0,q}^{-14/5}.                         \tag{2}
 \end{split}
$$
The connected function subtracts the
ordered product of the two means. In the
last line take the cutoff limit on a common
subsequence retaining the matrices for
(1) and these scalars for the countable
tests used. The line also holds if any
such accumulation point is used consistently.
It holds for the translation-corrected
prescription. The first two lines hold at
finite regulators. Only the last line
requires a period-dependent cutoff onset.

## 2. With one and two labels

Use the norms of Columns at exponent two,
also keeping fixed spare output exponents
as needed. Set $R_l=M_{q,l}=a_q/a_l$ for
$l\ge q$. Use $L=L_{l+1}$ on one step.
Ratio (3) gives
$$
   b_l\le C b_q(1+\log R_l)^2,\qquad
   p_l\le p_q R_l^\epsilon
$$
for every fixed $\epsilon>0$ after delay,
using the majorant for the indicated
finite product of losses. Below $q$
use $p_q$. In particular the fixed powers
of $L$, constants at either adjacent
index and $b_l$ fit this rule, by
Integration (3)–(4).

Let $B_l$ bound the supremum over roots of
either singleton, with scalar extractions
handled separately. At a start use the
stencil cost. At most $C R_l^4$ roots occur
since the single root is an ancestor.
The ratio $\rho_l/a_q=b_l^2/R_l$ of
Columns (1) controls derivatives of the
test at $l$. In Columns (5),(8) take,
for example, $\epsilon=1/100$ in the
lift and allow $R_l^{1/100}$ for the
remaining fixed losses. Then
$$
 B_l\le p_q R_l^{-9/20},\qquad
 |\Delta B_l|\le
  p_q R_l^{-9/20}M_{l,t}^{-1/30}\quad(q\le l\le t).                 \tag{3}
$$
Here a difference of bounds denotes the
norm of the difference of the arrays.
For $l<t$ use Columns (9) and the lift
difference in (8), paying
$L_t^{1/20}\le C R_l^{1/100}p_q M_{l,t}^{1/100}$
to change $M_{l,t-1}^{-1/20}$ to
$M_{l,t}^{-1/20}$. Since
$1/20-1/100>1/30$, this suffices. At $t$ use the
separate bounds. This use of Columns (9)
at an intermediate start needs just
its initial column bound and exact readings,
since the induction uses no comparison of
the two raw expressions at that level.
Both properties hold for the regular
stencil by Fields (4)–(5) with the actual
band and weights.

For the joint array and its step scalar let
$D_l$ be the larger of the two supremum
costs, only propagating the array. This is
a numerical bound, distinct from a column
$D_l^{(w)}$. Joint inputs at either start
are zero. As in Ratio (7), passage from
cover four to two at output gives
$$
 \begin{split}
 D_l&\le L^{101/100}D_{l+1}
       +p_l B_{l+1}^2\min(1,C e^{-c R_l^{19/20}/b_q}),\\
 D_l&\le p_q R_l^{-7},\qquad
 |\Delta D_l|\le p_q R_l^{-7}M_{l,t}^{-1/40}
                                      \quad(q\le l\le t).             \tag{4}
 \end{split}
$$
The undifferenced bound holds to the
respective start. Indeed at the forcing
the two supports have distance at least
$cR_l-C$ in sites, after projecting all
descendants and choosing the shorter lift.
The factor $(1+\log R_l)^2$ in the bound
on $b_l$ costs at most $C R_l^{1/20}$.
Use twelve powers from the exponential.
This bounds the forcing by $p_q R_l^{-8}$,
including the shift of index in (3).
The linear part uses Columns (2) at three
with $L^4$ children and $C_j\le L^{1/100}$.
For the difference one input in the
quadratic forcing is differenced, retaining
$M_{l+1,t}^{-1/30}$. Pay $L^{1/30}$ in
$p_l$. The weighted homogeneous coefficient
is at most $L^{101/100-7+1/40}$, so the
two estimates follow by descending
induction, starting for the difference
at $t$ with the first bound. These
estimates hold also with a fixed extra
unit of output cover, by taking the
correspondingly larger reserve on the
last step.

The joint root is incident on the two
projected profiles in its recorded cover.
Thus for cover $n$ at most
$C(R_l+(1+n)b_l)^4$ roots need be counted.
Use spare cover and, if necessary, a
factor $p_q R_l^{1/10}$ in addition to
$R_l^4$. The sums over roots and $l\ge q$
of the scalar bounds therefore give $p_q$
and $p_q M_{q,t}^{-1/40}$ respectively,
including the tail above $t$ by
$1\le R_l^{1/40}M_{q,t}^{-1/40}$ there.

At $l<q$ use the sum over roots for every
array and individual scalar increment.
At $q$ these costs are at most $p_q$.
For $l<q$ they are at most
$$
          p_q M_{l,q}^{-29/10},                                      \tag{5}
$$
with the extra factor $M_{q,t}^{-1/40}$
on differences. Indeed the linear factor
in this norm is $C_j L^{-3}\le
L^{-29/10}/2$. For the joint term use
the two singleton sums with coefficient
$p_l$. After multiplication by
$M_{l,q}^{29/10}$ the product of the
two powers in (5) costs
$L^{29/10}M_{l+1,q}^{-29/10}$.
Its first factor fits $p_q$ and the
second is at most one. As in Ratio (8),
this cost enters only the forcing.
The geometric sum proves the first two
lines of (2). In particular when
$t=q+2K$ and $q>K$, omission of the
tilded steps $l<q-K$ costs at most
$p_q M_{q-K,q}^{-29/10}$.

## 3. Removing the terminal cost

Use Limits §§3–4 with fixed cells of
side $3/2$. Center the pair in one such
cell up to a terminal spacing, or choose
the faces on terminal link planes with
a fixed positive margin around $z$.
At fixed $q$ the profiles in a cell are
separated. Use first the unaveraged
prescription of Limits. Test separately
the singleton and the two-label word
minus $w_{\{1,2\}}$ times the identity.
The scalar in this difference includes
the sign for the specified ordering.
In the label algebra this is extraction
after multiplying by the exponential
of minus the joint scalar with its
variables. In either test all extracted
scalars meeting only that cell cancel.
This remains true on filling the cells
with reflected copies, since the column,
the scalar and the whole transfer are
equivariant on terminal link planes by
Reflection §§3–5. The images used are
the same finite set of orientations and
spin signs as in Limits §4. A reversal
of order acts on the subtracted scalar
with the order sign of the two labels.

For a set $I$ of labels put $m(I)$ equal
to the number of cells met. Take $l_0$
fixed large independently of $q>l_0$.
Use the weight
$$
  \Omega_l(I)=r^{|I|}
       \begin{cases}
        M_{\max(l,l_0),q}^{(14/5)m(I)},&l<q,\\
        1,&l\ge q .
       \end{cases}                                                  \tag{6}
$$
Here $0<r\le1$ will be the reciprocal
of a large enough $p_q$. Since $m$ is
subadditive, the weight of a union on
disjoint labels is at most the product
of weights. Use the inside sums of
Limits (3), now denoted $g_l,h_l$ for
one and several cells respectively,
weighted by (6). The spare cover on
(3)–(5) pays $C(1+n)^4$ for the number
of possible single cells at a root.
This gives
$$
  g_l\le r p_q
     \begin{cases}
       M_{l,q}^{-1/10},&l<q,\\
       R_l^{-9/20},&l\ge q .
     \end{cases}
$$
In particular $p_l g_{l+1}\le C r p_q$
uniformly, using the increasing majorant
and its small-power bound above $q$.
No separate radius decreasing with $l$
is needed here.

For a set meeting $m\ge2$ cells the
traversal of Products §5 gives cover
at least $c_0(m-1)M_{0,l}^{19/20}$ for
$l\ge l_0$. In Limits (4) the cost of
changing weights from $l+1$ to $l$ is
at most $L^{14m/5}$. In fact we can
go directly to the weight at zero
for a scalar or an array on the last
step, at cost at most
$M_{0,l+1}^{14m/5}$. For all $l\ge l_0$
choose
$$
 \frac{28}5\log M_{0,l+1}
       +\log(4(1+C_jL))\le c_0 M_{0,l}^{19/20}
$$
by Integration (3)–(4). This is possible
since the right side grows as a fixed
power of $M_{0,l}$ and
$\log M_{0,l+1}=\log M_{0,l}+\log L$.
Thus the change costs at most the
spare cover of Limits (4) with
$e^{-c_0 M_{0,l}^{19/20}}/(4(1+C_jL))$
left over. This argument is on evaluated
profiles with no new cross-cell subtraction.
The input of the nonlinear bound is
$p_l(g_{l+1}+h_{l+1})\le1/2$ as soon
as the following induction holds at $l+1$
and $r$ is sufficiently small:
$$
                   h_l\le r e^{-c_0 M_{0,l}^{19/20}} .
$$
Indeed $p_l$ times the square of the
parenthesized sum is then bounded by
$r^2 p_q$ by the bound on $g$ and
Integration (4). Take $r p_q\le1$ for
this enlarged majorant. Limits (4)
now gives the induction from $h_N=0$,
and the same bound for the direct change
to weight zero, meaning $\Omega_0$.
For the finitely many earlier steps
the weight is constant. The same
linear and quadratic estimates give
$h_l\le C_{l_0} r p_q$ after decreasing
$r$ once more. These choices still
have $r^{-1}\le p_q$ with a larger
fixed constant in the exponential.

With the weight $\Omega_0$ each remaining
scalar touches at least two cells and
their sum costs at most $C d^4$ as in
Limits §3. The one-cell terms have
already canceled in the exponent. At
level zero the same bounds and Common
(3) give a total absolute majorant
$\exp(C d^4+C V_0)$ including all
arrays, where $V_0=(d/a_0)^4$ is the
number of terminal sites. Every term
contributing to the filled coefficient
meets each cell at least once. For $n_c$
cells the product of its weights is at
least
$$
             \big(r^2 M_{l_0,q}^{14/5}\big)^{n_c}.
$$
At each fixed $d,q$ take the cutoff
limit before applying Volume (6).
The matrices for the fields and the
covariant numbers subtracted for this
test have simultaneous limits by the
finite bounds and selection in §1.
These subtractions are linear combinations
of the original words and the identity
inside each cell. Thus the positive
forms of Limits §4 apply. The filled
bound to the power $1/n_c$, with
$d^4/n_c=(3/2)^4$, gives
$p_q M_{0,q}^{-14/5}$ for each
one-cell test. The product of the two
one-point functions satisfies the same
bound after increasing $p_q$. This
proves the last line of (2) for the
connected value. By Translations (5)
that value agrees exactly with the
corrected one on disjoint supports, at
each cutoff. The argument uses no
rotation through an oblique plane and
no exchange of the two regulator limits.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
