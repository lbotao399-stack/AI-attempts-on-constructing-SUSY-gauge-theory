# Short connector networks and the zero digit

## Failure of the forest reduction on rooted loops

At the zero digit of [the actual block](block.md) the
path is $1,2,3,4,-1,-2,-3,-4$ in signed axis notation.
Set only the first bond to $g$ and the others to identity.
The transport is $\operatorname{Ad}(g)$ even though
the child and parent roots coincide. Choose $g$ in the
positive ball with nontrivial adjoint, so the example
is also on support. A root rotation conjugates that
matrix. Its trace is unchanged. Consequently deleting
the edge or replacing it by independent Haar would fail.
The endpoint argument of
[the forest calculation §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_division_forest_dec25.md)
applies to the direct digit rules with identity zero
path. It cannot justify that deletion on our centered
path. We keep its actual fine-link distribution below.

## A sparse set of short products

Write $y=x_N$, $a=a_N$, $t$ as in [the variation bound](variation.md),
$k_0=\lfloor(\log y)^{1/6}\rfloor$ and
$h_*=\lceil y(\log y)^{3/2}\rceil$. A fixed multiplicative
constant in lengths or counts is allowed. Consider a
product of bounded matrix entries of the following kind.

* There are at most $C(1+k_0)$ groups, each made of
  at most $C(1+\log y)$ straight runs contained in a
  box of diameter $C h_*$ in fine units. Total length
  in a group is at most $C h_*$. Include all common
  and repeated segments. Allow a fixed number of extra
  single bonds per group.
* Average the product over site rotations off the
  retained $t$-lattice. The product can have external
  color arguments at retained sites. All group elements
  act in unitary representations, their adjoints
  or inverses. Besides fixed representations allow
  subrepresentations of at most $(1+y)^C$ tensor
  factors chosen from a fixed list per run. Use
  entries between unit vectors. Length above counts
  each distinct run, with common repeated uses in
  a tensor power. The test is multilinear in the
  entries of these representations.

Join groups whose site sets meet, and include a connecting
tree of length $C h_*$ per group if necessary, as dummy
reads. Merging intersecting dummy reads is allowed.
Each resulting component has at most one $t$-lattice
site because $M_{t,N}>C(1+k_0)h_*$. All components fit
local charts, including on a twisted lift. At fixed
exterior indices the rotation average factors on the
components. Their values have modulus at most one,
and a positive derivative of order $l$ in group
directions costs at most
$[C(1+y)^C(1+k_0) h_*]^l$ times the direction
weights. The infinitesimal action on a tensor power
is the sum of the actions on its factors. Its norm
on a unitary subrepresentation is no larger. Thus
path placement has only this extra polynomial cost
per derivative. The bounds are on individual matrix
coefficients and require no trace over a growing
representation. At a surviving site the test is covariant under
its rotation, and its value on an identity configuration
is an invariant tensor. At all eliminated sites it is
invariant. Site averages over different components
commute. Denote the resulting product by $F$.

Let $d\rho_t=T_t\,d\mu/\mathcal Z_{\rm ref}$ as in
[the output estimate](variation.md). Write $\Pi_t$ here
for projection of this measure onto the held level $t$
arguments, retaining its entire coefficient vector.
It may include further transitions below $t$. We prove
there is a scalar $c(F)$ in the fixed coordinates with

$$
 \|(\Pi_t)_*(F\rho_t)-c(F)(\Pi_t)_*\rho_t\|_{\rm TV}
                  \le C a^{1/3} .
$$

Only the unweighted coefficients of $F$ occur in this
assertion. The test at $\Pi_t$ may be an arbitrary bounded
Borel row. This distinction will permit an arbitrary
observed long-edge graph.

## Keeping long arrays away from two fixed roots

Take $u$ maximal with $H_u\le y^{1/20}$. By the delays
$H_u\ge y^{1/20}/L_{u+1}$, $u>t$ eventually, and
$A_u\le y^{1/3}$ after increasing the depth
at each fixed period. Through all levels $v\ge u$ any
two distinct retained sites are at least $H_v/H_t$
apart in level-$v$ units. This exceeds
$C'_{J_{v+1}} b_v(1+L(J_v))$ eventually. To see this
use $x_v=x+B_g\log H_v$, the delayed constants, and
$H_t\le(\log y)^{1/100}$. In particular a common short
chart of the one-child proof has at most one surviving
site. Every such site is also an actual parent site
throughout these levels. Include it in the support.
A support with two retained sites can cost the direct
long bound with its spare cover. Never remove a scalar
from it. The entry then retains both sites. All single-root
terms can be gauged in a frame fixed at that site when
present. For the linear estimate with that site present
use it for the norm anchor. The parent is exactly that
site. At a merger pay for this choice from the joined
support as in [the placement estimate](marks.md).
The long bound applies also when two separately carried
components first meet and both retain a site.

Place a commuting square-zero label on each of the $p$
components of $F$. Use the elementary exponential of
their sum at $N$. In the exact tree change each component
is invariant off retained roots. Thus there is no raw
tree variable left over at a deleted site. Subtract
its value at identity from each short scalar with the
full failed-mask correction. A value taken out on this
domain is independent of all surviving arguments by
the root-fixed frame. For estimates split the initial
entries by the actual good test and its complement,
joining the latter by the [flag rule](marks.md).
These preliminary numbers and arrays together have
total cost over their $p$ occurrences at most $P_N$,
where one may choose

$$
 \log P_N\le C(1+k_0)(1+h_*/b_N)
   +C(1+k_0)(1+J_N)^3(1+\log y)^3,\qquad
 \lim_{N\to\infty}\frac{\log P_N}{y}=0 .
$$

Indeed the connected covering count is bounded by
$C(1+k_0)(1+h_*/b_N)$ by walking the paths and dummy
connections. The direction and derivative orders are
at most $J_N+1$ with moment $J_N-2$. These cost at
most the second logarithmic allowance. On a bad branch
one retains the original bounded value. Include a fixed
spare cover before the mask change. The packing sum
on an enlarged support costs at most an extra exponential
in its cover from the site hits, as in the flag rule.
Any necessary constants involving the index in the
**exponent per ball** can be kept fixed by using a fixed
output reserve, for example eight, or bounded by
$(1+\log\log y)^{1/10}$ times the first term in this
display by delay. This latter choice also has the stated
limit. No factor exponential in the enclosed volume
is used.

## A decay bound without color projection at the surviving root

Sum over all anchors and all nonempty subsets of these
components with a common radius $\eta$. Use the absolute
norm with spare covers. An isolated occurrence is already
summed over the children. Use the unprojected version of
[the one-child calculation](columns.md) through just
one inverse power of $R=L_{v+1}$. On zero slots the
value at identity has been extracted. A first variation
of the fine logarithm costs $C_j/R$ in the old direction
norm. So does its value on the radial segment in a
fixed axial frame at this root, by the zero-order
exponential row. The Taylor estimate uses the first
differential integrated on that segment, and on positive
outer derivatives use at least one differentiated
direction or a delayed higher variation. With open slots
each costs $C_jR^{-3/2}$ and all contractions already
have the higher gains. The long, forced and unmarked
attachment estimates need no color zero. In particular
there is no assumption that the first gauge differential
of a covariant tensor vanishes. This proves the linear
bound $C_j/R$ including its new scalar, without the
child count. Take it at most $R^{-2/3}/2$ by the
pre-ratio choice. On terms with two held sites the
spare decay applies before any common gauge is chosen.

For the nonlinear estimate root a connected collection
at one marked input and sum that occurrence over all
anchors. Bound hits by the remaining total costs with
spare cover. Every additional occurrence costs a scale
polynomial times the total, by the two tree expansions.
These polynomials and the extra $R^{2/3}$ admit the
upper bound $(1+y)^C$ uniformly up to $N$, by delay.
Take $\eta=[P_N(1+y)^{C+2}]^{-1}$, enlarging the
exponent for the finite number of conversions. The
remaining multiplier is at most $R^{-2/3}/2$.
Thus at $u$ the weighted sum of nonconstant entries
is at most $M_{u,N}^{-2/3}$, while the scalar costs
over all levels are bounded by
$1+(1-3^{-2/3})^{-1}$. This argument uses the
**total** of all initial costs only once. Extracting
$p$ labels costs $\eta^{-p}$, with

$$
 \frac{p\log(1/\eta)}y
 \le C(1+\log\log y)^{1/10}
             \frac{(1+k_0)^2}{\sqrt{\log y}}
 + C\frac{(1+k_0)^2(1+J_N)^3(1+\log y)^3}{y}
 \longrightarrow0 .
$$

The full scalar exponential contributes the number
$c(F)$ upon extraction. All other terms have at least
one surviving entry. Exponentiating the regular majorant,
summing the disjoint packing and using the unmarked
estimate at $u$, their total cost is at most

$$
 C\eta^{-p}\exp(C A_u) M_{u,N}^{-2/3}
 \le C a^{1/3}.
$$

Here $\log(1/a)=\log(1/a_0)+(y-x)/B_g$. The remaining
actual kernels are contractions by [the exterior estimate](vacuum.md).
This proves the claimed variation inequality on the
open vector and all retained data.

## Recovering a positive comparison without a sector denominator

If $m_t=\mathcal Z_{\rm ref}^{-1}\int\|T_t\|\,d\mu>0$,
take $\gamma_t=\|T_t\|d\mu/(\mathcal Z_{\rm ref}m_t)$.
Otherwise the measure itself is zero and one may use any
invariant probability. Apply the complete-line row $\xi$
to the variation inequality. The identity before averaging
gives

$$
 m_t|\gamma_t(F)-c(F)|\le 2^{dV_t} C a^{1/3},\qquad
 \|(\Pi_t)_*\rho_t\|_{\rm TV}\le m_t .
$$

Hence one may replace $c(F)$ by $\gamma_t(F)$ for cost
at most $(1+2^{dV_t}) C a^{1/3}\le C a^{1/4}$ in the
vector comparison. The possible smallness of $m_t$
has canceled. The positive law used here is the **same**
for all the tested products. This is required when
summing elementary degrees. No individual winding
sector has supplied a nonzero vacuum hypothesis.
