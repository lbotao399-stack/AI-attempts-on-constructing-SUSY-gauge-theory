# Products in the marked integration with no minimum distance between the labels

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the physical test norms](overlap_division_tests_dec24.md)
through **03a9868a7c80506500e10256c51aba3189100132**,
[local §2](overlap_division_local_dec24.md) and
[components §§3–5](overlap_occupied_components_dec24.md),
blob **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
Here the small parameter is the size of a physical
smearing per site. We do not assume that different
insertions use disjoint sites as in the separated
application of November (126.22)–(126.25).

## 1. Source norm

At the bare input take the centered current columns
and pair columns of [insertions](overlap_division_insertions_dec24.md),
with products of independent profiles, and allow
an additional pair column of external degree two
at the same site. Its coefficient will be fixed
below. Give every external variable square zero
and the parity of its field, collecting labels in
their fixed source order. The marked factor is
the exponential of the sum of these entries on
the left of startup (1). The fine clover is
unmasked. The raw slots come before the
projected input slots and comparison slots.
For clarity about signs, on two odd labels
the coefficient of $\eta_1\eta_2$ in
$(1+\eta_1 X_1)(1+\eta_2 X_2)$ is $-X_1 X_2$.
For $b$ odd labels of single slots this gives
$(-1)^{b(b-1)/2}$ times the ordered $X$ word,
the field-order value. To obtain the polynomial
$\Phi$ in insertions (2) from this computation
apply that sign once. A composite pair inserted
as a single even term uses the stated ordered
pair with its assigned coefficient. These rules
apply also when its two source variables are odd.
In a product one takes the actual permutation
of the source variables. The contact
exponential is restored in source order.

At subsequent levels the input consists of
increments in the regular exponent and the
packing entries. Every entry is a total even
monomial. It has a specified anchor in its
support. Linear transport uses the parent anchor.
For a connected term take an incident original
marked anchor projected to the current scale,
for instance the first in the label order.
At every use include that anchor and the parents
of the original test arguments in its support.
Group sums of contributions on the same
assigned data before estimating, retaining the
branches and all negative tests. A marked short
regular scalar has been made zero at identity
by extraction as in local §2.

Take nonnegative radii $r_j$ and put
$r_I=\prod_{j\in I\ {\rm labels}} r_j$.
Use the sum of the regular and exceptional
costs rooted at $o$, at support exponent
two, with tests at $s$ as in tests §1.
For an array $G$ write
$$
 \|G\|_{s,r}=
    \sup_o \sum_{\substack{I\ne\varnothing\\\mathrm{label\ sets}}}
          r_I\sum_{\substack{i\ {\rm at}\ o\\
                          \mathrm{entries\ carrying}\ I}}
                 e^{2n_{b_s}(X_i)} c_{i,s}.                         \tag{1}
$$
Here $c_{i,s}$ already includes the profile
operator norms, slots, derivatives and
moments as applicable. The analogous norm
on extracted scalars takes the absolute
contributions on their recorded supports.
At the microscopic input use the finite
cost of the raw stencils in linear §1,
including the regular clover cost. The flagged
complement of the raw stencil uses the
per-flag payment of insertions §2.
Throughout, the total number of labels and
the number of profiles active at a site
are unrestricted. Decompose sums according
to external degree $|I|$, independently
of the number of surviving slots.

## 2. The quantitative map

At fixed input step $s+1\to s$ write
$\mathcal T_s G$ for the linear operation
of [linear (1)](overlap_division_linear_dec24.md)
summed from all child roots, without any
average or inverse matrix. For its scalar
use $\mathcal U_s G$. Write $\mathcal N_s(G)$
and $\mathcal V_s(G)$ for the rest of the
marked output and the rest of the extracted
scalar, respectively. For the same radii on
both ends one has
$$
 \begin{aligned}
  \|\mathcal T_s G\|_{s,r}+\|\mathcal U_s G\|_{s,r}
        &\le C L^{4-w}\|G\|_{s+1,r},\\
  \|\mathcal N_s(G)\|_{s,r}+\|\mathcal V_s(G)\|_{s,r}
        &\le p_s\|G\|_{s+1,r}^2,\qquad
                                   p_s\|G\|_{s+1,r}\le1/2 .          \tag{2}
 \end{aligned}
$$
Use the first line separately on $w=3,7/2$,
or the larger bound for a mixture. On
components with zero constant reading in
[tests (3)](overlap_division_tests_dec24.md)
one may replace $L^{4-w}$ by $L^{4-w-\nu}$.
A raw input uses the first estimate on its
stencil coefficients. For any fixed finite
number of additional output support units
one can use the same estimates with adjusted
constants. The number $p_s$ can be taken as
$C_{L,h}(1+b_{s+1}+S_{x_{s+1}})^C$ after
a common delay. The linear constant $C$ is
fixed before $L,h$.

For the second line one also has the absolute
multilinear majorant
$$
  \sum_{\substack{k\ge2\\\mathrm{marked\ occurrences}}}
          p_s^{\,k-1}\prod_{\substack{1\le j\le k\\
                                   \mathrm{factors}}}d_j             \tag{3}
$$
in the following precise sense. For the
$k$-homogeneous operation use $k$ inputs
with bounds $d_j$ in (1). Its symmetric
multilinear coefficient, with the usual
$1/k!$ in polarization, is bounded by
$p_s^{k-1}\prod_j d_j$. A sum of different
input types can be majorized by substituting
their sum for each $d_j$. To require an
occurrence of one designated type one may
use its size there times $k$ and full bounds
elsewhere. Increase $p_s$ for a fixed factor
in summing the geometric majorant. In
particular the degree-two output generated
by the degree-one input is bounded separately
by the square in (2). Every nonlinear term
uses at least two actual marked occurrences.
They may come from the same fine site,
intersecting supports or different sites.

## 3. Proof of the product estimate

For the first line of (2) use the first
estimate of tests §2 before counting the
$L^4$ children of the output root. On
applying the complement estimate at a
given degree take the reading and the
cancellation separately for each label
set at its assigned input root. The larger
output exponent and spare unit on the
input allow the root and ball operations
of that proof.

For the nonlinear part first pass from (1)
at the input to a hit sum at exponent
one. A fixed site belongs only to supports
whose root is within $C(1+b_{s+1})(1+n)$
at cover $n$. The number of possible roots
costs at most $C(1+b_{s+1})^4(1+n)^4$.
Sum the latter polynomial against the spare
exponential. The support-enlargement, slot,
kernel and derivative estimates of local §2
therefore apply to all marked inputs with
a hit allowance at most
$C_{L,h}(1+b_{s+1}+S_{x_{s+1}})^C\|G\|_{s+1,r}$.
The tree estimate at a hit itself only
requires the hit bound times a fixed such
polynomial to be small. Indeed the ratio
after the cover reserves is at most
$4(2b+1)^4$ times the undistinguished hit
in that proof. The same estimate is used
at the intersection logarithm and the
restoration of exclusions. The hypothesis
$D\le y^{-u}$ in local §1 suffices for
arbitrary asymptotic smallness of this
ratio and of its one-extra-factor error.
For the current **rough** estimate one
can use the displayed small fixed ratio:
the factor outside a single occurrence
is left as a power of the marked hit.
All unmarked and seed errors still use
the original delay.

More explicitly, in both connected sums,
in the changes of masks and in the final
packing restoration, multiply all individual
marked bounds by
$$
         \frac{c}{(1+b_{s+1}+S_{x_{s+1}})^M\|G\|_{s+1,r}}
$$
when the input is nonzero. The constants
$c>0$ and $M$ are chosen after the fixed
cover reserves and $L,h$. For this rescaling
use absolute sums with **independent** label
choices at each vertex. A forbidden overlap
is zero in the original algebra, so the
independent bound is larger. The factorial
in each exponential is unchanged. At fixed
external and internal order the actual
slot labels in an incoming nonzero product
are distinct within their list, including
in the raw third list. A send, open or
accept decoration of [regions §2](overlap_occupied_regions_dec24.md)
therefore has its original row bound.
The possible partners in different
occurrences are counted by summing the
target signed coordinate and checking
the matching. One discards the matching
restrictions only **after** assigning these
decorations. No factorial of the tag count
appears. On a raw failure keep the marked
roots touching each flag until using the
fixed multiplicity estimate of insertions
§2. The products by assigned sets are
bounded by the reduced per-flag exponential
before the independent overcount.

The rescaled hit fits the convergence
margin of components §5, with enough
spare cover for all output weights used
here. All newly freed tests at flagged
components still require a flag in a
supplying component. Their weights use
actual prescribed sets. Relative to a
fixed output hit a recovery of position
moments after a merge costs only fixed
polynomials in the covers, in $1+b$ and
in the attached lengths, as in local (3).
For profile estimates a merged test is
admissible on each incident subterm.
Products, the integration, the finite slot
maps and the gauge derivatives have the
same bounds with these coefficient norms.
Every connected term contains the new
anchor. Hence the rescaled rooted output
sum is bounded by a fixed constant, or
by a fixed power of $1+b+S_y$ absorbed
below. This argument includes the scalar
values and their mask corrections. It
uses the clustered expression before the
indicator changes for the rough bound on
those corrections. All contributions
involving exactly one marked occurrence
give the linear operation, including the
linear terms of every such change. Undoing
at least two multipliers gives the second
line of (2). To see the individual
multilinear bound, apply the same
argument with $k$ unit input types, each
given $1/k$ of the scaled allowance.
For the coefficient using each type once,
division by $k!$ costs at most
$k^k/k!\le e^k$ after undoing the weights.
This constant is included in $p_s^{k-1}$
for $k\ge2$. This proves (3).

In particular the coefficient using two
labels is the integral with both insertions
and all their shared kernels, with the
connected subtractions in the exponent and
the actual packing. There is no separate
sampling of their common gauge field.
The column normalizations and all products
here precede the final vacuum division.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
