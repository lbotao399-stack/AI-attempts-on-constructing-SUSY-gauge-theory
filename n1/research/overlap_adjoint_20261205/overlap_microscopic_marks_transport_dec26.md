# Transporting an auxiliary contact without contracting it a second time

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
We use the exterior substitution before integration of
Proposition 118.6 and Lemma 118.7, pp. 954–955, the stationary
extension of (13.7)–(13.10), and the short-support estimates
of (126.4)–(126.17), with the actual adjoint rows below.
The results are conditional on their cited inputs.

* [Common §§1–4](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Spin history §§1–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Step §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Kernels §§1–4](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Integrand (1)](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Repair (1)–(3)](overlap_occupied_repair_dec24.md)
  **675aca93ccc4f06c717cfcd21657901feff34368**.
* [Chain (2)–(4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Variation (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Columns (2)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Local (4) and §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Marks (1)–(3)](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Linear §§1–4](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Products (3)–(7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.

## 1. Two copies of the output sources

Use the massless SU(2) adjoint overlap fit of Common, with
trivial center background, periodic links and spin antiperiodic
in all four directions. Keep the undivided Majorana polynomial
and one vacuum denominator. A physical insertion at the original
level $N$ has the centering of Products. We want to allow the
**raw** auxiliary insertions $B_s\lambda$ of Contacts on the
left of the physical word. Here $B_s$ is the product of the
actual auxiliary columns, including the waves, to level $s$.
It is distinct from the measured ternary mean. This question
persists even without measured links.

At fixed links and draws introduce the original ordinary source
$\theta$ in the microscopic slots and the source $\zeta$ in
all slots at $s$. Write $C$ for the charge matrix and $\Psi$
for the occupied ket. Subtract just the self contact of
$\theta$, leaving the contacts involving $\zeta$. By Words (2)
the resulting generating polynomial is the image of
$$
 \exp\!\left(\theta^T C^{-1}B_s^T\zeta'
           +\tfrac12(\zeta')^T B_s C^{-1}B_s^T\zeta'\right)
             \Phi(\Psi;\theta+B_s^T\zeta)                          \tag{1}
$$
under the assignment $\zeta'\mapsto\zeta$. Both copies
are odd exterior variables anticommuting also with $\theta$.
A permutation of the external slots uses its prescribed
sign. To verify (1) expand the half form of the stacked
source. The two mixed terms agree since $C^{-1}$ is skew
and the variables are odd. The half form of $\theta$ alone
has been removed. The self contact of the auxiliary source
is included even on words without a physical label.
All these are identities before division, including on
a component with zero empty coefficient.

Extract any stencils of Products from (1) in the same order
as without the exponential. The coefficient at degree zero
in $\zeta'$ before identification is the centered calculation.
The other terms have the following **local** realization.

* In expanding the centered physical exponent, each occurrence
  of a microscopic letter may instead supply its mixed
  factor from $\theta^T C^{-1}\zeta'$ at that site, with
  $\zeta'$ now on the finest lattice. Equivalently use
  the substitution of the odd letter by that letter plus
  $(C^{-1}\zeta')_i$ in field order for a slot $i$.
  Indeed a linear source acting on this sum exponentiates
  to the product of the two generating factors since both
  source terms are even. Comparing exterior coefficients
  proves the substitution for all ordered monomials and
  their exponent, including repeated coordinates.
  In operator order first implement the field conversion
  of Words (3) on the remaining ordinary letters, with
  the signs for moving the other odd factors to their
  indicated positions. A replaced letter is already a
  field-order factor. It gets no additional factor of
  $\mathrm i$.
* Add the site half form of $\zeta'$ with $C^{-1}$ as a
  sum in the exponent. For tracking its multiplicity one
  can multiply this form by a scalar parameter and retain
  its coefficients. Only finitely many powers can contribute
  to a fixed observed degree.
* On every step with column $S$ including the wave use
  $\zeta'_{\rm fine}=S^T\zeta'_{\rm coarse}$ on these slots.
  Apply the usual centered transfer to the occupied ket.
  These operations on different copies commute at fixed
  arguments, with the usual exterior signs. Take the
  **same** gauge integral and all the same choices for
  both copies. A $\zeta'$ slot can never be paired in the
  occupied Wick rule. No integration is made over this
  copy of the variables.

Indeed composing the substitutions gives $B_s^T\zeta'$
on every such slot, while Chain (2) gives $B_s^T\zeta$
for the other copy. This yields (1). In particular this
procedure has not multiplied an already integrated
coefficient by a separately averaged gauge-dependent
column. Identification of the two copies at the end is
a homomorphism of exterior algebras. At fixed $s,d$ it
is a bounded linear map of the two coefficient spaces.
Several levels below $s$ are obtained by a single
substitution of the sums of their actual columns on both
copies, using the shared draws.

## 2. Step estimate

We give the local estimate needed to sum these terms.
Refer to a slot of $\zeta'$ as an **external slot** in
this calculation, and to the ordinary particle, hole or
raw centered slots as **ordinary slots**. At a step
$r+1\to r$ let $j=J_{r+1}$ and $L=L_{r+1}$.
Use the evaluated marked array norms of Connected (1),
with two moments and six normalized link derivatives as
in Local §2. Include every external site in the support
and in the moment of the farthest slot. Sum the absolute
coefficients in these extra indices, giving them weight
one. The ordinary slots keep their original weights $h_r$.
For a fixed coefficient one can use labeled copies of
each half form, with the exponential divisor, to do
this estimate. Work with a fixed bound on the resulting
number of slots of the second copy. Keep the original
physical scalar subtractions outside the new calculation.

For one incoming root carrying $p\ge1$ external slots,
with the combined coefficient and its slots a color
singlet, the linear step on these coefficients satisfies
$$
 \boxed{\displaystyle
       \|T_r G\|_A\le C_j L^{-4}\|G\|,\qquad
       \|T_r G\|_A\le C_j L^{-5}\|G\|
                                    \quad(p\ge2).}                \tag{2}
$$
The first bound improves to $C_j L^{-9/2}$ for $p=1$
and even ordinary parity. Here $A$ is a prescribed
fixed output cover reserve and the input exponent is
two. These are bounds **before** the $L^4$ child count.
There is no extracted numerical scalar with $p>0$.
The external degree is additive in every nonlinear
coefficient. With per-root input sizes the estimate on
a term on $k\ge2$ marked parts is
$$
             p_r^{\,k-1}
                    \prod_{\substack{1\le i\le k\\\mathrm{parts}}}
                             \|G_i\|,                              \tag{3}
$$
as in Products (7), including the child sums. Here $p_r$
is a scale polynomial of Step (4). Purely physical inputs
obey the old rules. In particular the full old exponent
at external degree zero is unchanged.

Use the choices of Step §1. At index $j$ take these bounds
on lists through $j$ and the corresponding finite number
of external slots, including the two neighboring orders
and the raw stencils. Include the pre-ratio constants in
the lower bounds on $L$, then the thresholds for $h$ and
the fixed-ratio costs in Step (3)–(4). Only the fixed
low orders above are needed. Any prescribed lists are
eventually included. Bounds on the finitely many earlier
steps can have fixed constants for those lists.
No choices are made anew as the measured word varies.

## 3. Proof of the step estimate

**Accounting for the column.** For a fine slot $i$ at
site $v$ in the new copy, use the column of Integrand §1
with the actual centered boxes of Spin history §1.
The sum of the probabilities for the compatible
displacements into $v$ is $L^{-4}$. In fact one
centered box has this residue distribution, preserved
by convolution. The prefactor is $e^{z_r/2}L^{3/2}$.
Each signed adjoint path has norm one on real links,
and the output site lies within $C_j$ coarse units of
the parent of $v$. Thus, with $v_0$ the prescribed
fine root and $\pi$ the parent map, the output sum in
column $i$ with second moment satisfies
$$
  \sum_{\substack{u\\\mathrm{coarse\ output\ slots}}}
       (1+d(\pi(v_0),u))^2 |S_{ui}|
             \le C_j L^{-5/2}(1+d(v_0,v)/L)^2 .                    \tag{4}
$$
Here distance uses the sites of the slots in the
periodic maximum norm. Component sums cost only a
fixed internal dimension. For several columns
use the moment on one of them, bounding the maximum
by the sum over choices, with unweighted sums on
the rest. The input moment of the farthest slot
suffices. The same argument includes ordinary
ends with the corresponding absolute moment. No
factor $L^4$ occurs per external slot.

The whole path displacement is bounded by
$2(j-1)(L-1)$, with the forest, tree gauge,
clipping and repair dependencies of Kernels §4.
Use all the genuine predicates on each branch.
These extra read sets about each given end have
finite radii at fixed ratio and lie in the first
cover ball there after the delays. On a regular
short lift the change of the path from its value
at identity and its positive normalized derivatives
through order six cost at most
$$
           C'_j(1+b_{r+1})^{C'_j}(t_{r+1}+t_r)
$$
per unit scalar path weight, in the common axial
frames of Marks §4. Here $b_r,t_r$ are the cover
radius and link scale of Columns. This follows by
inserting the variations into the ordered products
and inverse products, with the fixed lengths and
anchor distance bounds on the lift. The tree
rotations at the ends obey the same calculation.
On the regular interior the clipping agrees with
the links. A change in the scalar wave costs at
most $C|z_r|$ times the column with wave zero.
For a general support of cover $n$ the derivative
and read-set estimate can instead use an additional
fixed power of $1+n$. Indeed the displacement of
an end from the chosen root is at most
$(2b_{r+1}+1)n$ on the cover. On a forced part
use the value bound, retaining the full inspection
set. Derivatives required on smooth factors at a
fixed choice use the smooth raw clipping of
Integrand §1. The estimates never differentiate
a branch indicator.

**Nonlinear terms.** At fixed incoming arguments
the step first substitutes each new variable
linearly. In the exterior coefficient algebra
its multiplication is ordinary signed wedge
multiplication. It is a coefficient of the
active fermion calculation, with its order
retained. No new send or acceptance between
ordinary slots is permitted by a new variable.
In particular each surviving ordinary send
still specifies its actual target by list and
coordinate, prior to any positive overcount.
The product of absolute sums in the external
indices majorizes their exterior product by
the triangle inequality. At an overlap the
common column data and all the occupied operations
remain those of the original integration.

For the sum over supports the input-to-hit loss
is bounded by $C(1+b_{r+1})^4(1+n)^4$ as in
Connected §3. Enlarge the support by the paths
and halos just specified before testing unions,
sharing the original choices. At the output,
the parent images of the old cover balls use
the same compression as in Marks §3. Each of the
boundedly many additional ends requires at most
a fixed number of extra balls, since its entire
inspection radius at fixed ratios fits inside
$b_r$. This is a fixed factor per marked
occurrence. For the derivative costs of the
paths at a moved anchor, distribute the at most
six derivatives before summing and use the
second-moment direction bound. This costs a
fixed power of $1+n$ and a scale polynomial
of Step (4). Spend the available input cover
and the prescribed reserves on these polynomials
in cover, exactly as for the moved ordinary
derivative anchor. A failed predicate still
requires an assigned flag or an actual noise
event in its read set, with the guard costs of
Step §2. Increasing the support does not introduce
an exceptional term with no supplied event.
The bare failures at physical stencils have the
same fixed multiplicity as in Marks §2 because a
replacement has the same position and has added
no physical label.

For more detail on the bound, include all
these one-step losses in a scale polynomial $Q$
in the hit of each marked input. At fixed $k$
rescale the $i$th nonzero marked input by
$c/(k Q\|G_i\|)$, using $Q$ large enough to
include the additional powers in Marks (1)–(3).
The ratio $4(2b+1)^4$ times the resulting hit
can be kept below $1/2$ for each required tree
sum, with $b$ the current cover radius. The
unchanged unmarked terms use their original
smallness. The absolute rooted sums then give
(3) on undoing the rescaling, absorbing
$k^k/k!\le e^k$ and the fixed partition counts
in the scale polynomial. This works separately
on a degree in the formal half form in §1,
using independent copies and the exponential
divisor. For an output placed at a prescribed
root one uses the parent of one incident marked
root, hence at most $L^4$ children for that
choice and the hit bounds for the others.
These factors are also allowed in $p_r$.
This proves (3) with fixed degree and no
assumption of smallness on the given numerical
values of the sources.

**One occurrence.** We detail why the scale
polynomial of the preceding paragraph is not
paid on each linear step. Use Columns §2
and the restricted link and moment orders of
Local §2. With one distinguished occurrence
any additional unmarked vertex retains the
factor $x_{r+1}^{-1/2}$ times a scale polynomial
by Marks §3. It absorbs the just computed
extra costs for the paths. The same argument
applies to a wave error. On exceptional and
guard terms use the original seed, tail and
forced-entry gains of that reduction. A nonempty
ordinary contraction retains the two end
gains $\sqrt{b_L}/h_{r+1}$ in Marks §4,
where $b_L$ is the contraction bound there.
Here the external columns in value use (4)
without a scale polynomial. Positive derivatives
on their transports in the short calculation
have the preceding weak factor. Thus the
same slot-weight choice works, allowing the
fixed pre-ratio factors for finitely many
external slots. For long incoming support
$n\ge\lceil L^{1/3}\rceil$ use the ordinary
one-occurrence estimate before cancellation
as in Columns §2. The value and moment in
(4) give only pre-ratio factors there. For
a positive derivative on a new path use
the weak factor in normalized units on
the smooth pieces as above, with a fixed
power of $1+n$ paid from spare cover.
The long contribution has the required
$L^{-5}$ gain since
$L^5 e^{-cn}\le n^{15}e^{-cn}$ there.
All errors with fixed-ratio constants and
a weak or tail factor are bounded by
$L^{-j-2}$ after Step (3)–(4).
These estimates concern the delay on
**one** step. They do not require a product
of scale polynomials over the depth.

On the remaining regular short part, use one
common lifted ball including the external
ends. Its cover cost is fixed before the
ratio, by the bound on the projected diameter
in Columns §2 and since the new ends have
bounded displacement in coarse units at
fixed $j$. Changes of the indicators to
the common ball keep the old tests on
the corrections, as in Marks §4.
The ordinary open factor per slot is
$C_j L^{-3/2}$ by Spin history (7).
There is no active projection or inverse
at a $\zeta'$ end. Its factor is
$C_j L^{-5/2}$ by (4). Terms with $k$
open ordinary slots therefore already
give the power
$$
                          L^{-(5p+3k)/2} .                         \tag{5}
$$
As in Marks §4 extra active slots beyond
the finitely many needed for this power
have a summable geometric majorant. For
$p\ge2$ the exponent in (5) is at least
five. For $p=1$ and $k\ge1$ it is at least
four and at least $11/2$ if $k$ is even.

For $p=1$, $k=0$ one needs the extra
power from a gauge curvature. In the
principal term there were no ordinary
contractions, so there is just the single
external adjoint slot in the input. Transport
its color to the old root, with the inverse
transport on the column. For each lifted
position and spin the coefficient at identity
is fixed by the simultaneous adjoint action.
It is zero since the adjoint has no invariant
vector. Resolve equivariant tensors before
taking absolute values, as in Linear §2.
The first differential on a constant one-form
is zero too, by the infinitesimal gauge identity
with a potential zero at that root. These
assertions apply to the transported tensor
before its multiplication by the column.

For the leading coarse-to-fine logarithm
the constant part is bounded by $C_j/L$
in the direction norm, and the remainder
after this constant is bounded by $C_j/L^2$
by Linear (4). The same bounds hold on
first variations. Higher variations and
the errors on the first two arguments have
the bound of Columns §2,
$$
    C'_j(1+b_{r+1})^{C'_j}
     \left(t_{r+1}+S_{r+1}^{-1}(1+|Z|)^{C'_j}\right),
$$
where $Z$ is the Gaussian list in the stationary
extension. The moment, guard and complementary
tail estimates there apply with the same powers
on the lifted support. To bound the value of
the transported tensor, Taylor expand through
the first differential at zero on the inner
range. The linear term loses its constant
argument, and the second-order remainder
has two factors $C_j/L$. For one derivative
expand the first differential once, with
the same two alternatives. With two or
more derivatives the only terms without
a small error have at least two first
variations. This uses no seventh derivative.
A derivative on a density or path uses
the weak factor or the undifferentiated
tensor estimate. Thus the tensor has the
additional $C_j L^{-2}$ bound including
the six derivatives, with the errors
absorbed by delay. Multiplying by (4)
gives $C_j L^{-9/2}$. This proves (2).

This argument uses the passive dependence
on the source variables of (1). Treating
a new variable as an ordinary insertion
and allowing it to make Wick pairs would
remove the degree constraint and lose (2).
There is no claim of the same bound for
a general charged coefficient supplied
with a free color tensor at a distant
point.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
