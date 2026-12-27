# Coincident products with one prescription on all finite sublists

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§7.1, 12.2, 16.1, 48, 118–120, 126–127
and the hypotheses of the estimates below.
Keep the actual massless four-axis antiperiodic
trajectory of Common schedule.

* [Common schedule (1)–(3)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Integration §§1–3](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns (1)–(10)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Fields (1)–(5), (16)–(26)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Fixed marks §§1–6](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Physical stencils and fine contacts (1)–(2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Inverse (6)–(7)](overlap_division_inverse_dec24.md)
  **f12ef0115a40495304f9fa842698258455c299b8**.
* [Birth §§1–3](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Scalar §§1–3](overlap_division_scalar_dec24.md)
  **ada8435b94c8e452577f8dfbb943ba1707e3d01c**.
* [Products §§1–4](overlap_composite_products_dec25.md)
  **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**.
* [Step §§1 and 5](overlap_composite_step_dec25.md)
  **00e1f47fca40616f1b903db9a731aa1e24dd7e00**.
* [Comparison §§1–3](overlap_division_matching_dec25.md)
  **061511da4e56bdaf8803377ff2c4d9539ff4e5ce**.
* [Buffer §§1–2](overlap_gram_buffer_dec25.md)
  **14c4ebce9b5a33ac1f97f09c6948b71512718cbf**.
* [Signed instructions §1](overlap_spin_repair_dec25.md)
  **6bf8084a4db06129c35acf754e2be2dc60282466**.

## 1. Physical coordinates and the reference levels

Fix once the schedule, the levels, and
the physical coordinates of Common schedule
§1. Every spacing $a_s$ is a specified
constant multiple of the same $a_0^1$
there, with $a_0=a_0^2$. Keep the same
$x_*$ and the same units in all profiles.
We give a prescription on every finite list
of the field coordinates $V_w$ of Fields
(2), including the raw derivative tests.
The identity acts as a scalar. The exact
choice of representatives of **total**
derivatives by profile differentiation
will be treated separately.

For weight $w>0$ let $r_w$ be the first
level with $J_s\ge\lceil w\rceil$. It
exists and is independent of the cutoff
and volume. For a field tested on its
reference level $r=r_w$ use Inverse
(6)–(7) in physical units. To specify
the conversion, express the local polynomial
in the radial coordinates of Fields (1)–(2),
with the original geometric connection and
the raw spinor. In the coefficient with
$n$ linear radial curvatures and $k$
spinors the change to the reading at
$r$ per unit physical volume is
$$
             a_r^{-w} t_r^n h_r^k .                                \tag{1}
$$
Indeed a curvature of degree $l$ uses
$a_r^{-2-l}t_r$ and a spinor of degree
$l$ uses $a_r^{-3/2-l}h_r$, by Fields
(3)–(4). Apply the conversion **after**
writing out the polynomial, keeping all
commutator terms and the original numerical
and coupling factors. Thus for the clover
current with curvature divided by the
reference coupling the result is
$a_r^{-7/2}t_r h_r/(2/\sqrt{x_*})$,
and for an unscaled gluino pair it is
$a_r^{-3}h_r^2$. At the bare end the
current stencil still has the $g$ of
Physical stencils (1) when given in its
units. No coupling in the microscopic
measure is changed. In reading coordinates
the field vector per unit physical volume
will be denoted by $v$. Conversion (1) is
invertible, preserves the weight and
parity, and is fixed through both limits.

For a nonempty finite set $I$ of labels
of dimensions $\Delta_i$ use Fields
(19), and, for at least two labels,
the following reference:
$$
 \begin{split}
 w_I&=4+\sum_{\substack{i\in I\\\mathrm{labels}}}(\Delta_i-4),\\
 r_I&=\min\left\{s:\ J_s\ge
       \max\left(|I|,5,4+\left\lceil
        \sum_{\substack{i\in I\\\mathrm{labels}}}
                         \max(0,\Delta_i-4)\right\rceil\right)\right\}.
 \end{split}                                                       \tag{2}
$$
For a singleton take its own $r_{\Delta_i}$.
Every subset has reference at most that
of the set. In particular no change in
the maximum number of fields to be tested
causes a change of reference for an
existing field or product. Each level specifies a reading at a fixed
length in this schedule. There is one
physical fit for the entire list. The factors
$a_r^{-w}$ in (1) can equivalently be
written $(a_0^1)^{-w}(a_0^1/a_r)^w$,
with all dimensionless numbers fixed at
the outset.

A start $T$ is either the microscopic
level $N$ or a retained level $t<N$
of Birth §1. Require $T$ greater than
the reference levels for the given word.
Use the common signs, tests, aligned
supports and placement rules of Columns
§1. For estimates fix $p$ and a dimension
bound $\Delta$, and put
$$
 D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil).
$$
Test with $D+1$ derivatives per position.
The maps are the same when this estimate
is made at a larger $D$. In using Columns
(3) for a subset it suffices to restrict
the input norm to its required orders,
using for a stronger test requirement
the expansion through its actual top
$\bar w=w_I$. More explicitly the case
of an extra derivative on the test
remainder is bounded directly with the
power of $\rho_{s+1}/\rho_s$ for that
derivative. The terms of total order
less than the Taylor remainder order
use no extra derivatives. One may
first bound a subset in the norm with
its own needed number of derivatives
and then use that bound on the smaller
unit ball of the larger list. The
estimates for a set meeting more
than one separated group below will
only use evaluated profiles.

## 2. Construction at fixed regulators

Write $\mathcal T_s$ for the linear map
including the sum over the $L^4$ children,
$L=L_{s+1}$, with no averaging factor.
Let $\mathcal N_s$ be the nonlinear
increment of Connected (2) with the
aligned placements of Columns §1.
Apply both at zero external sources on
the fitted density, never differentiating
the fit. The scalar maps will be denoted
by $\mathcal U_s,\mathcal V_s$ as in
Scalar (1). The sources have square
zero and the parity of their field.
The exponential entries are even in
combined parity. In reporting coefficients
use the actual permutation to source
order and convert by $(-1)^{b(b-1)/2}$
once on the whole coefficient of $b$
odd labels, as in Birth §1. The centered
slots have the fine contact convention
of Physical stencils (2), including
marks sharing a site. The calculation
uses the undivided polynomial at each
configuration.

For one label of weight $w$ let $r=r_w$,
and at $s\ge r$ use the lift and ordered
inverse of Columns (6)–(7):
$$
   G_s^o(\{i\})(f_i)
        =a_r^4\big(\mathcal D_s^o\mathcal L_{s,r}v\big)(f_i),
   \qquad v\text{ in the component }(w,0).                          \tag{3}
$$
Thus at $r$ the column is dual to the
readings of weight $w$ with all lower
readings zero through total order $w$.
For $s<r$ use $\mathcal T_sG_{s+1}$.
Equation (4) of Columns with the inverse
factors of (7) gives the same recursion
above $r$. For instance for the two
lowest weights the coefficient at $T$
is $a_T^4$ times the ordered product
of the single-field inverse matrices
from $r$ times the physical vector, by
$a_r^4 M_{r,T}^{-4}=a_T^4$.

For $|I|\ge2$ construct the proper
subsets first. At $s\ge r_I$ use
$\bar w=w_I$. Put $Q_T=0$. With the
placement at the corresponding parent,
run first down and then up:
$$
 \begin{aligned}
  A_s&=\mathcal T_s Q_{s+1}
                  +[\mathcal N_s(G_{s+1})]_I,\\
  z_s^o&=(\mathcal P\mathcal D_s^o)^{-1}\mathcal P A_s^o,\\
  Q_s^o&=A_s^o-\mathcal D_s^o[z_s^o]
                         \qquad (T>s\ge r_I),\\
  v_{r_I}^o&=0,\qquad
  v_{s+1}^u=L^{-4}\mathcal M_s^{-1}(v_s^o-z_s^o)
                         \qquad (u\text{ a child of }o),\\
  G_s^o(I)&=Q_s^o+\mathcal D_s^o[v_s^o]
                         \qquad (r_I\le s\le T).
 \end{aligned}                                                     \tag{4}
$$
When $w_I<w_0$ omit all coefficient
operations on the empty space, so $G_s=Q_s$.
At $s<r_I$ simply take
$$
     G_s(I)=\mathcal T_s G_{s+1}(I)
                    +[\mathcal N_s(G_{s+1})]_I .                   \tag{5}
$$
Only the actual orders of these
finitely many earlier steps enter
their link norms. All derivatives
in the external profiles are kept.

**Exactness.** All $v_{s+1}^u$ over one
parent in (4) have the same transported
coordinates. By Columns (6) their images
sum to $\mathcal D_s^o[v_s^o-z_s^o]$.
Adding $A_s^o$ proves (5) also for
$s\ge r_I$. The resulting $G_s$ at $r_I$
has all prescribed readings zero.
There is no projection onto field
coordinates below this fixed level.
The starting term for $I$ is precisely
$\mathcal D_T^o[v_T^o]$ at each root.

The numerical coefficients of this
starting term in their root frames are
the same at every site. To see this
use induction on $|I|$. For singletons
it follows from Columns (4). In taking
the readings in (4) here all tests are
formal local polynomials on the lifted
support, including the indicated
derivatives on any diagonals. Translation
of an output site by one translates its
finer preimages by the corresponding
multiples. The proper subset inputs are
translated copies at that level by
induction, and this property holds
for $Q_T=0$. Each translated Taylor
polynomial has the same relative
coordinates. A seam sign on the
external list is exactly that of the
output reading. The connected maps and
the averaging of the anchor therefore
give the same $z_s$ at all roots and
translated copies of $Q_s$. The upward
recursion gives the assertion for $v_s$,
and (5) continues the covariance to
the lower levels. For any step this
assertion about arrays uses translations
by that step's output lattice acting
on the finer profile arguments. At
the microscopic level it proves
translation covariance of the entire
**nonscalar** starting exponent. The
extracted scalar terms still have
their own placements.

In particular a multi-label field
counterterm at $T$ has a single
position, a stencil of weight $w$ of
the same parity as $I$, and at most
$w_I-w$ profile derivatives in total.
For a physical start there are no bare
indicators. For a retained start keep
the masks and use the new letters on
the left of the incoming ket, as in
Birth §§1–2. This includes the scalar
stencils with no open slot. All
substitutions into finer data use one
joint history on overlaps.

## 3. Uniform bounds and the second start

Use the rooted cost of Connected (1)
on a single set with the profile norm
of §1, compact vector bounds, cover
exponent two and the orders at the
actual level. For the start use the
stencil cost as in Columns §2. Write
$W_s(I)$ for the scalar per root in
Scalar (1). For any fixed $0<\epsilon\le1/10$
we claim
$$
 \begin{aligned}
  |G_s(I)|+|Q_s|+|z_s|+|v_s|+|W_s(I)|
       &\le C_{\epsilon,I} M_{0,s}^{w_I-4+\epsilon},\\
  |\Delta G_s(I)|+|\Delta Q_s|+|\Delta z_s|
         +|\Delta v_s|+|\Delta W_s(I)|
       &\le C_{\epsilon,I} M_{0,s}^{w_I-4+\epsilon}\omega_s
                       \qquad (s<t).
 \end{aligned}                                                     \tag{6}
$$
Only defined terms are included. The
difference is retained start $t$ minus
physical start $N$, with the same
unmarked integration, and
$\omega_s=M_{s,t-1}^{-1/20}$. The
constants are independent of depth,
period, root and eligible start. In
particular (6) gives Fields (22) with
$L^{\kappa_I s}$ replaced by $M_{0,s}^{\kappa_I}$
at $\epsilon=(2|I|-1)/(40p)$.

**Nonlinear input.** For a product with
$q\ge2$ nonempty disjoint parts the
one-step bound on the multilinear term,
including the scalar, is
$$
     p_s^{q-1}
        \prod_{\substack{1\le l\le q\\\mathrm{parts}}}
                       |G_{s+1}(I_l)| .                            \tag{7}
$$
Here $p_s$ is a scale polynomial of
Integration §1, allowing a fixed
multiplicative constant for the
finitely many earlier levels of a
given list. To check (7), use the
product test estimate of Fixed marks
§3. For fixed orders of two disjoint
argument lists each concatenated
ordered derivative occurs once at
most, so the estimate has constant
one. The anchored to hit loss is
$C(1+b_{s+1})^4(1+n)^4$ at cover $n$,
and the costs of anchor and path
moves on the current derivative tests
are as in Columns §2. Use the rooted
tree sum of Fixed marks (1), scaling
each of $q$ input types of nonzero
cost $d_l$ by
$c'_j/(q d_l(1+b_{s+1}+S_{s+1})^{C'_j})$
at $j=J_{s+1}$. Choose the constants
on this step for geometric ratio
at most $1/2$ in both expansions
and the restoration. Removing the
factors and keeping the exponential
divisor costs $q^q/q!\le e^q$ times
the indicated powers. This is (7)
after enlarging the scale polynomial.
Terms of zero cost are omitted. As in
Connected (2) this estimate on the
absolute sums with the divisor also
gives the geometric sum for arbitrary
numbers of evaluated insertions at
sufficiently small radii. For a prescribed
set of at most $p$ labels a fixed
factor depending on $p$ for the choice
and ordering of the parts suffices.

For the raw failure bound count at
most $p$ occurrences at one initial
position. If $p$-label groups are on
disjoint supports, only one such
group can be active there, even on
a differentiated profile. A failed
site can serve at most $(2C_D+1)^4$
positions for the finite stencils of
these fields. Thus before discarding
any restrictions in the majorant its
cost is at most
$C_{D,p}t_N^{-Dp(2C_D+1)^4}$ as in
Fixed marks §2. For the finitely many
possible dimensions and degrees through
each starting index include the required
powers in the delay. For larger lists
use the corresponding eventual starts
of (2). This pays the cost by a fraction
of the per-site exponential startup
gain, independently of the number of
groups. The retained start has its own
good tests. No bound on bosonic powers
by the number of spin coordinates was
used.

**Growth.** A fixed product of the
local constants in (7), in Columns
§§2–4, and of any fixed powers of
$L_{s+1}$, $b_s$ and $S_{s+1}$ is
bounded by $C_\eta M_{0,s}^\eta$ for
every $\eta>0$, by Integration (3)–(4)
and $x_s=x+(11/(3\pi^2))\log M_{0,s}$.
Use this observation for forcing terms
and endpoints only. For a singleton,
(3) here and Columns (8)–(9), with
$\epsilon/2$ in the inverse growth,
prove the two bounds on $G_s$ at and
above its reference. At $s=t-1$ one
can use the separate bounds. For any
set the steps below its reference are
finite and have fixed bounds on
the sums, by (7) and the ordinary
one-input estimate of Columns (2)
with the lowest weight. The extra
factor $\omega_{s+1}/\omega_s=L^{1/20}$
at such steps is fixed.

Induct in $|I|$, with all the indicated
$\epsilon$ available on the smaller
sets. For the terms of (7) use
$\epsilon/(8p)$ on each part. Since
$$
   \sum_{\substack{1\le l\le q\\\mathrm{parts}}}
                      (w_{I_l}-4)=w_I-4 ,
$$
the cost is bounded by
$C_{\epsilon,I}M_{0,s}^{w_I-4+\epsilon/4}$.
Indeed the accumulated losses in the
exponent at $s$ are at most $\epsilon/8$
and all remaining local factors, including
the change from $s+1$ to $s$, fit into
the other $\epsilon/8$. For $s<t-1$
telescope the product once to obtain
this bound times $\omega_s$ using the
same local allowance also for $L^{1/20}$.
At $t-1$ use the separate bounds on
the two starts.

Now $\mathcal P Q_{s+1}=0$ at every
child. By Columns (3), after counting
children and applying either output
map extracting $z_s,Q_s$ the linear
multiplier is at most
$$
     C_j L^{4-\max(w_I+1,w_0)} .
$$
In units $M_{0,s}^{w_I-4+\epsilon/2}$
it is at most $C_j L^{-1+\epsilon/2}$.
Take $L(j)$ large enough for
$C_j L^{-1+1/10+1/20}\le1/4$ on all
eligible lists, using the pre-ratio
projection bounds. For the upward
choices of $K$ and the constants of
Columns use their already fixed
pre-ratio values. These requirements
involve no fixed-ratio constants.
The forcing after projection fits the
units just stated. Summing the downward
recursion from $Q_T=0$ gives the bound
on $Q_s,z_s$ with $\epsilon/2$.

For the difference the short readings
are common and vanish on $\Delta Q_{s+1}$.
The multiplier now costs one further
$L^{1/20}$. A change of the output map
itself costs $C_j\omega_s$ by Columns
§4 times the unchanged input to that
map. In this latter term apply the
undifferenced result with smaller
exponent, for instance $\epsilon/4$
in place of $\epsilon/2$, to absorb
the local factors, including the
linear input multiplier. At $t-1$
use both undifferenced bounds.
The downward geometric estimate thus
holds for the differences of $Q_s,z_s$
with exponent $\epsilon/2$ and
the additional $\omega_s$.

Along the ancestors of a given site
the upward recursion is exactly
$$
       v_s=-\sum_{\substack{r_I\le i<s\\\mathrm{ancestor\ levels}}}
                            \mathcal L_{s,i} z_i .
$$
Apply Columns (8) with $\epsilon/4$.
Relative to $M_{0,s}^{w_I-4+\epsilon/2}$
the sum is bounded by a constant times
$$
  \sum_{\substack{r_I\le i<s\\\mathrm{ancestor\ levels}}}
      M_{i,s}^{-\epsilon/4}
     \le \frac1{3^{\epsilon/4}-1}.
$$
For the difference use the second line
of Columns (8) on the changed inverse
or $\omega_i\le\omega_s$ on the changed
$z_i$. Multiplication by the endpoint
lift in (4) and its difference now
gives (6) for $G_s$. The extra endpoint
allowance is $\epsilon/2$. Finally
$$
       W_s(I)=\mathcal U_s G_{s+1}(I)
                         +[\mathcal V_s(G_{s+1})]_I .
$$
Apply the result for $G$ with smaller
exponent, the ordinary one-input
estimate and (7). They give both
bounds in (6) for the full scalar,
including the contribution of the
lifted coefficients.

## 4. Scalar subtractions and their locality

For a singleton subtract the full $W_s$
at each step. It is a sum of identity
terms at original sites with profile
derivatives, since the initial linear
lift only uses such tests and no later
map on the numerical array changes
the argument of a profile. An odd set
has zero scalar. For an even set of at
least two labels the weight $w_I$ is
an integer. If negative subtract nothing.
Otherwise, at each scalar support use
the short lift of Scalar §2 with central
site $z$ of the root, and set
$$
      W_s^{\rm loc}(\Phi)=
                   W_s(\mathsf T_{w_I,z}\Phi).                      \tag{8}
$$
Here $\mathsf T_{w_I,z}$ takes the Taylor
polynomial of total degree $w_I$ at
all arguments equal to $z$. For a
product of profiles this is the sum
of the products of the individual
Taylor terms of combined order at
most $w_I$. On supports failing the
short lift criterion of Scalar §2 take
zero for (8). Lift the positions with
their prescribed spin signs. A common
change of sheet has sign one for this
even list. The central child at every
level exists since each ratio is odd.

Use the unit $C^{D+1}$ bounds on the
profiles, supported in a fixed box $B$.
In the case of (8) a support of cover
$n$ gives remainder norm at most
$C_I(1+n)^{w_I+1}\rho_s^{w_I+1}$.
This follows by Taylor expansion on
the derivatives of total order at most
$w_I$ and by their own weights for
higher derivatives, using (1) of
Columns. Without the lift $(1+n)\rho_s$
is bounded below by a positive constant
in the same units, so the direct bound
suffices. Only roots within
$C(1+n)b_s a_s$ of $B$ contribute,
at most $C_B a_s^{-4}(1+n)^4$ roots.
The same bound applies to the central
terms. Spend spare cover on the powers
of $1+n$. For $w_I\ge0$, after taking
$\epsilon=1/20$ in (6), this gives
$$
 C_{I,B}
 M_{0,s}^{\,4+w_I-4+1/20-(w_I+1)}
             b_s^{2(w_I+1)}
       \le C'_{I,B} M_{0,s}^{-9/10}.
$$
For $w_I<0$ the exponent without the
Taylor gain is $w_I+1/20\le-19/20$.
The same reasoning with the second
line of (6) gives the additional factor
$\omega_s$ on the common levels, since
the central placement and lift criterion
are fixed on the aligned records. Thus
for the total scalar **remainder** of
$I$ the difference is bounded by
$$
 C_{I,B}\left(
  \sum_{\substack{0\le s<t\\\mathrm{common\ steps}}}
             M_{0,s}^{-9/10}\omega_s+
  \sum_{\substack{s\ge t\\\mathrm{physical\ start\ only}}}
             M_{0,s}^{-9/10}\right)
      \le C'_{I,B} M_{0,t-1}^{-1/20}.                              \tag{9}
$$
In the first sum use
$\omega_s=M_{0,s}^{1/20}\omega_0$.
The same estimates apply when retaining
the scalars only from steps at and
above a fixed observation level.

Use precisely the exponent of Products
(11) at the start $T$, summing (3)
and the local terms of (4) over the
starting sites, minus the sum of all
$W_s^{\rm loc}$ with $s<T$, including
the singletons. Take the coefficient
of the exponential with all indicated
sources in their assigned order. The
operator for $T=t$ acts before the
transfer below that level. For $T=N$
it acts on the full microscopic word.
In either case the coefficients of
subsets are defined without any
spectators. In particular all products
of the counterterms on disjoint label
subsets of a partition occur with the
actual source sign. This proves
multilinearity, graded permutation and
restriction to sublists by the nilpotent
exponential. The vacuum coefficient is
unchanged. There is no separate division
by the vacuum for a part of a word.

Every multi-label term of this exponent
is local in the arguments of its external
profiles. Including profile derivatives
it has dimension at most $w_I$ by
(4) and (8). On any tuple with no
common point of its closed supports,
every derivative at coinciding arguments
has a vanishing factor. Thus the term
vanishes. For two groups with disjoint
closed supports the initial exponential
factors in the combined even algebra.
For pairwise disjoint supports the
result is exactly the ordered product
of the corresponding single fields,
with the stated conversion of signs.
These identities are at finite cutoff
on the same microscopic measure.

## 5. Separated groups and measured operators

Partition a fixed word into groups of
at most $p$ labels with distances at
least $2\delta_0>0$ between the supports
of distinct groups. Within one group
use the preceding construction. Across
groups the starting array and all scalar
subtractions vanish, and the evaluated
arrays satisfy (5) down the whole
interval. In fact every lift evaluated
on such profiles vanishes even in the
intermediate arrays, by its diagonal
profile test. Hence whenever the two
prescriptions are defined, they agree
by induction in $|I|$ and down the
levels. One only needs the references
of the individual groups to implement
this evaluated prescription.

If $I$ meets $m\ge2$ groups, then
for sufficiently large $s$ the evaluated
arrays and their scalars satisfy
$$
    |G_s(I)|+|W_s(I)|
       \le C \exp\{-c(m-1)M_{0,s}^{19/20}\},                       \tag{10}
$$
with a further factor $\omega_s$ in
the difference bound for $s<t$.
Here and in (10) the costs are per
root and $C$ may depend on the finite
word. To prove this, every surviving
entry reads at least one descendant
point from each group. For a given
nonvanishing summand pick one per
group. The enlarged cover balls at
level $s$ have physical diameter at
most $C b_s a_s$. For $s$ large they
contain at most one picked point each.
Traversing a tree of these balls at
cover $n$ and adjoining the points
costs at most $C n b_s a_s$ length
and at least $2\delta_0(m-1)$.
Consequently $n\ge c(m-1)M_{0,s}^{19/20}$
by Columns §3. Use exponent four at
output and pass to exponent two. The
gain is at least that of (10) with
twice its exponential rate. In the
recursion (5) the linear cost before
this gain is $C_j L$ at most, from
Columns (2) and counting the $L^4$
children. The forcing costs at most
$C M_{0,s}^C$ by (6)–(7) and induction
on proper subsets, since the word is
fixed. These factors and the additional
$L^{1/20}$ in the difference are paid
by half the gain for large enough $s$.
At $t-1$ use the separate estimates,
then proceed downwards. For the
finitely many lower levels adjust $C$.
The scalar sum at a fixed period has
the bound (9) for its change, using
(10) after counting the sites there.
The bound independent of the number
of groups needed in a filled torus
is a separate calculation.

**Pulled-back radius.** The individual
step widths for the actual substitution
and for the conditional law in Buffer §2
are finite at the fixed index and ratios.
They include the joint independence
range of Signed instructions §1,
the oriented alternatives, raw gauge
tree, clipping decisions and all bonds
and endpoints. They do not use the
infinite sums of the analytic estimates.
Include all these widths in Integration
(3), in child units. Then a one-step
read at level $l-1$ can be enlarged
by at most $b_{l-1}$ child sites after
dilation. Unused conditional bonds and
choices integrate to one and the
restriction of the instruction law
is the one on those reads, as in
Birth §1. The initial stencil, mask
and guard at $t$ fit a ball of radius
$C_I b_t$ there. Since $b_{l+1}\le2b_l$
and $L_{l+1}\ge3$, the physical radius
on pulling the whole read to the
microscopic lattice is at most
$$
  C_I b_t a_t+
   \sum_{\substack{t<l\le N\\\mathrm{finer\ steps}}}
                    b_{l-1}a_l
       \le (C_I+1)b_t a_t .                                        \tag{11}
$$
This tends to zero for $t\to\infty$.
A separated pair of enlarged dependence
sets uses the joint conditional law of
Buffer §2. Independence is only at fixed
finer arguments, with the common gauge
integration still to be taken.

**Operator size before compensation.**
At $T=t$ estimate the measured operator
including the full scalar subtractions
before any cancellation. For fixed
profiles a Taylor polynomial of (8)
has norm bounded by $C_I(1+n)^{C_I}$
on its support by the same diameter
bound and the ordered derivatives.
At fixed physical period write $V_s$
for the number of sites at level $s$.
With spare cover the total cost at a
step $s<t$ is at most $C V_s M_{0,s}^C$
by (6) and (10), including the singleton
costs. At $t$ the ordered raw letters
have operator norm at most one, and
the clovers with their indicators
obey the first-step bound of Fixed
marks §2. There are only finitely
many types in this word. Thus its
operator norm before compensation
by the integral is bounded by
$$
        C(V_t M_{0,t}^C)^C\le \exp(C' V_t).                         \tag{12}
$$
Here the finest term pays the sum
over previous levels by $V_s/V_t=M_{s,t}^{-4}$,
and the nilpotent coefficient uses at
most the word length many factors.

The estimates prove the same local
subtraction rules and comparisons for
every fixed list with no dependence
of the prescription on any containing
list. Further work is needed for
reflection, the limits, and derivatives
realized by differentiation on profiles.
No conservation identity or grade
follows from (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
