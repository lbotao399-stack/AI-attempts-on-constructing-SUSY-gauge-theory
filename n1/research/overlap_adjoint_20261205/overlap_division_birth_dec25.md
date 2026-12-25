# Installing the current on a retained interacting density

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17 and C14.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [combined §3](overlap_division_combined_dec25.md)
and [forest (3)–(5)](overlap_division_forest_dec25.md)
through **6035437150052e3d4c73827cc0b8292153a79b44**.
We adapt [November (127.1)–(127.4) and (129.1)–(129.4)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
by performing the first step with the new letters
still to the left of the incoming density. This
avoids representing a measured raw letter as
an already normal-ordered excitation.

## 1. Local reading and its pulled-back support

Take $1\le t\le N$. At $t=N$ use the original
raw stencils of [insertions §2](overlap_division_insertions_dec24.md).
At $t<N$ use the same local formulas on the
level-$t$ links and $X$ slots, including $h$ and
$t_t=\tau(x_t)$ in the stencil units. More
explicitly use $F_p\cdot X_\alpha/(h t_t)$ and
$X_\alpha\cdot X_\beta/h^2$ with the order and
color convention there. At this intermediate
birth multiply the individual stencil by the
indicator of its good neighborhood: the root,
the clover paths and all their incident tests.
Use this same fixed-size neighborhood also on
a pair. There is no such indicator at the
original bare birth. The chosen intermediate
operator has uniformly bounded norm at fixed
$h$ even on the complement of the good set,
where it is zero. The variable $t$ here counts
levels, whereas $t_s$ with a subscript is always
a derivative unit.

Let the exponent at the chosen birth be the
sum of the degree-one smeared columns and
the degree-two diagonal terms of collision
§§1–2, constructed below with this starting
level. Apply its exponential on the **left**
of the ket then present and include the
scalar correction of scalar (6) for the
steps from $t$ to zero. The incoming ket
without the new marks is the original
density through $N-t$ auxiliary steps,
including its wave changes. At a fixed
history this is a linear reading of
$v_t^{\rm hist}$ with the new gauge arguments
at $t$ and the final empty bra. Thus in
the microscopic measure the centered row
in each new letter is its row of $B_t$,
by [chain (4)](overlap_occupied_chain_dec24.md).
The gauge scalar uses the actual draw of the
clover on that history. In mixed coefficients
use combined (4). For clarity, if $I$ denotes
the elementary centered word followed by $k$
new letters, its source order puts the elementary
slots first. Work first in the exponent convention
of connected §1, on the coefficient ket
with the elementary sources already first.
A product of $k$ odd singles moves their
variables to the left with factor
$(-1)^{k(k-1)/2}$. An explicit pair has
its assigned sign and ordered slots.
Collect all source permutations, including
those of any explicit pairs. To report the
new odd tags in the ordered $\Phi$ convention,
multiply the **whole** homogeneous coefficient
on $b$ new odd labels by $(-1)^{b(b-1)/2}$
once, including contributions from pair and
scalar subtractions carrying those labels.
This changes no norm. The elementary order
in combined (4) has not been changed. Explicit
equation and fine contacts incident on
the centered rows are subtracted using
the actual $B_t$ before evaluation.

A link, tree, predictor or repair read by a
row of the substitution at one step uses a
window of radius at most $C_L$ in child units,
including the instruction dependence range.
Thus the pullback of each stencil including
all its arguments is supported within
$C'_L a_t$ in physical length about its
assigned root, by the geometric sum of
these windows. Here one can use the sampler
on the entire collection of links and tags:
at each step the conditional kernel for
just the requested outputs has precisely
these dependencies. Indeed other bond
densities integrate to one at fixed shared
choices, the unused local choices are
normalized, and the repair law restricts
as in [repair §1](overlap_occupied_repair_dec24.md).
The use of one underlying history keeps
all intersections at coincident or nearby
supports. For disjoint enlarged dependencies,
the conditional draws on those supports
factor at fixed original links, iterating
the same argument with the joint independence
range of the repair instructions. Products
after gauge averaging need not factor.
Both $a_t$ and this support radius tend to
zero if $t\to\infty$.

## 2. The first step from $t$

On the exact input in [integrand §1](overlap_occupied_integrand_dec24.md)
use the list of the newly measured raw
letters **before** the two lists of
[regions §2](overlap_occupied_regions_dec24.md).
Apply [rectangular (6)–(7)](overlap_occupied_determinant_dec24.md)
to their combined word. At the new ends omit
the argument projection $P_1$ or $1-P_1$.
Do not omit the graph factor $1+C_{t}$
of the compatible input, with $C_t$ here
the stationary displacement, or the other
two lists. For instance a measured letter
can contract into the existing regular
exponent or into a selected factor of the
existing packing. These are actual edges
of the combined matching. A contraction of
two measured letters uses their indicated
order. Inserting all eligible contractions
against the old exponent before the step
would give the odd derivations of (127.3).
The combined matching instead includes the
change of reference and the integration
in the same ordered word.

Within the third list all $X$ letters
anticommute, so repeats give zero before
the expansion. With the list identity
included in a signed target there is one
possible receiver of that target. Thus
the absolute bounds in regions §2 still
use a fixed number of lists. Both end
sums follow from [curved transfer §4](overlap_occupied_curvature_dec24.md)
before an argument projection. The same
open gain applies, and the enlarged send
constant can be used in choosing $h$ once.
These estimates are uniform for the widths
$L^{N-t}$ of the incoming comparison.
The base stencils have the six derivative
bounds of insertions §2 on their good
domain. They have the same tests as regular
entries, so a failure or a change of masks
has the full forced attachment in connected
§3. In particular one never differentiates
the indicator of the new operator. In a
failed neighborhood the term retains its
old assigned domain, even if a larger
common test has failed. There is no
unmasked large coefficient at this birth.

All interactions with the incoming arrays
other than the stationary background are
therefore included in the hit estimates
of [linear §§2–4](overlap_division_linear_dec24.md)
and [connected §3](overlap_division_connected_dec24.md).
In the principal single occurrence at flat
links the stationary displacement vanishes,
the constant open row reads $L^{-3/2}$ on
the corresponding band and the affine curl
is $L^{-2}$ times the coarse curl with
the same $t_{t-1}/t_t$. These equalities
are valid also at width $L^{N-t}$ by
[bands (4)](overlap_occupied_bands_dec24.md)
and linear (2). The first derivative of
an end multiplying a one-slot clover of
zero flat value gives zero. Hence linear
(1) has its first and third bounds with
the prescribed raw readings. The second
bound is needed only **after** this step.
Connected (2)–(3) hold on the same raw
input coefficients, the same profiles and
the actual $t$-level unmarked arrays.

## 3. One family of finite observations

Use $t$ as the top index in inverse (1)–(7),
tests (4)–(6), collision (1)–(11) and
scalar (1)–(6). All lower steps are the
same maps as in those notes. Use the
fixed $x_*$ and the same reference vectors,
with input coefficient
$$
                         a_t^4 C_{t,0}v_0 .                          \tag{1}
$$
In particular relative to the clover at
$t<N$ written with $g_t=2/\sqrt{\beta_t}$
the analogue of inverse (6) is
$L^{-7t/2} t_0 g_t C_{t,0}/(t_t (2/\sqrt{x_*}))$.
This is just the conversion of (1) to
that level's units. At $N$ use the actual
$g=2/\sqrt{\beta_{\rm bare}}$. The matrices
in this construction depend on the starting
level. The two-profile term has coefficient
$v_t^o$ from collision (6), placed at site
$o$ of this lattice. All profiles are sampled
at the corresponding positions $a_t o$.
These positions belong also to the finer
meshes. One may therefore take the test
norms on the cells of **all** descendants
down to level $N$, with the new birth using
only its central value. This gives the same
bounds by restriction, including tests (2).
For scalar (3) use the central site at
each assigned root as the common center,
independently of the choice of $t$.

Let $\mathcal A_t$ denote the resulting
linear observation on $v_t^{\rm hist}$,
including the empty bra. For $t<N$ it
satisfies the following bound at the
physical radii of scalar §3, where the
coefficient norm is the norm of a linear
functional on the output Hilbert space:
$$
 \boxed{\displaystyle
     \sum_{\substack{D\\\mathrm{observation\ sets}}}
               r_D\,\|[\mathcal A_t]_D\|_{\rm op}
                                      \le e^{C V_t}.}              \tag{2}
$$
Indeed each measured $X$ slot has norm one.
The stencil norms and bounds in collision
(3),(8) give cost at most $C r$ at each
birth site in the exponent. For the
**uncompensated subtractions** use (1)–(4)
of scalar at each level $j<t$. The total
absolute degree-one scalar there costs at
most $C r V_j$, by connected (2) on
the degree-one array in collision (3).
For the local terms (3) of scalar, each
positive Taylor order costs at most
$C(1+n)^j$ for order $j\le3$ by scalar §2.
The product costs at most $C(1+n)^3$,
after the fixed profile reduction. The
number of choices is at most $C(1+k)^3$
for $k$ profiles. Use the spare exponential
in the cover and the remaining $2^{-k}$
of scalar §3. Thus these scalars cost at
most $C r^2 V_j$ on level $j$ by scalar
(2). Summing $\sum_{0\le j<t\ {\rm levels}}V_j
\le V_t/(L^4-1)$ and using the exponential
series proves (2). This argument does not
replace the bare scalar by the much smaller
integrated remainder when estimating the
operator. At $t=N$ an extra polynomial
in $x_N$ in the exponent would be harmless
for the finite definition but is not used
in combined (5).

At $t=t(N)$, (2) fits the joint estimate
of combined (5) after (2) there. In particular,
write $F_t$ for the normalized integral of
the observation alone and $F_t^{\rm joint}$
for its integral with the elementary sources
of [forest §1](overlap_division_forest_dec25.md).
For sufficiently large $N$,
$$
 \boxed{\displaystyle
   \|F_t^{\rm joint}-H_J F_t\|_{\rm phys,r}
                                      \le C_R a^\varepsilon .}     \tag{3}
$$
The norm is the sum on both label lists at
the radii in (2) and combined §3 respectively.
Indeed the full coefficient maps at this
birth are gauge invariant under the induced
action, including the masks and spin lifts.
The flag and scalar contributions use the
same complete history and are independent
of all elementary tags. Use (4) of forest
followed by full integration. The analogous
statement at a retained depth is (4) there
with this actual observation. No estimate
on the total variation of its leading
measure uniform in $t$ follows from (2).

Equation (3) makes sense without comparing
two different choices of the current. Such
a comparison is needed for the relation
of $F_t$ to the renormalized microscopic
$F_N$. In particular (3) has not been
applied with $t=N$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
