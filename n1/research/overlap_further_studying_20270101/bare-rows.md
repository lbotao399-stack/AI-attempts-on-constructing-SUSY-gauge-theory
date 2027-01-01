# From the original plaquette weight to the first physical Ward insertion

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the [gauge weight §1](../overlap_adjoint_20261205/gauge_weight.md)
with periodic gauge links, the adjoint half-overlap with all
four antiperiodic signs, zero mass and trivial center background.
All estimates are before division by the vacuum. We prove the
Wilson row estimates used in [Startup §§1–2](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
and give an order-explicit estimate for repeated hits of the
**same** collar, useful when applying [the odd density operation](ward-density.md).
The real selectors and all threshold choices are fixed during
variations of the coupling. The local gauge construction is
that of [the fixed source, pp. 190–193](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).

## 1. A single weight for arbitrarily many collar hits

Take the actual bump $f=e^{-1/\tau}$ for
$\tau=1-240^2(2-\operatorname{Tr}U)>0$, zero otherwise.
With probability Haar write
\[
   w(U)=\int f(V) f(U^{-1}V)\,dV,\qquad
   W=w/w(1),\qquad 0\le W\le1 .
\]
For a plaquette use ordered link derivatives of norm-one
Lie directions, left or right, with repeated hits allowed.
Entries of inverse links use the corresponding inverse
action. Denote by $D_B$ a word of length $|B|$ in these
derivatives. For any partition $\pi$ of an ordered list
of $m\ge1$ such operations into nonempty subwords,
there is an absolute $C$ such that
\[
  \left| W^{1-|\pi|}\prod_{B\in\pi} D_B W \right|
       \le C^m(m!)^2 W^{1/2}.                                      \tag{1}
\]
The expression on the left is extended by zero where
$W=0$. This is a smooth extension at each fixed order.
The bound is uniform in the number and sizes of the
blocks and in the field. Replacing each block by
a logarithmic derivative gives
\[
  \left| W\prod_{B\in\pi} D_B\log W \right|
       \le C_1^m(m!)^3 W^{1/2}.                                    \tag{2}
\]
For first derivatives alone use (1), including a
product of forces from several different words.

**Proof.** In the integrand put $\sigma=\tau(U^{-1}V)$.
Only $\sigma>0$ contributes, including upon taking
finitely many derivatives. At such a point represent
an ordered word of length $k$ by a mixed first
derivative in $k$ distinct exponential parameters in
the appropriate product order. Give each parameter
complex radius $\epsilon\sigma/m$. The product
perturbation of the plaquette, including its inverse,
costs at most $C k\epsilon\sigma/m$ by telescoping
unitary products and using $\exp(C k\epsilon\sigma/m)$
for the intermediate norms. This applies also with
the same link appearing more than once. Thus
$|\sigma_{\rm new}-\sigma|\le C' k\epsilon\sigma/m$.
For small fixed $\epsilon$, the real part of the
continued reciprocal is at least
$(1-k/(4m))/\sigma$. The multivariable Cauchy bound
for the mixed derivative is therefore
\[
          f(U^{-1}V)(Cm)^k
               \sigma^{-k}\exp[k/(4m\sigma)] .
\]
No holomorphic continuation across $\sigma=0$ is used.

For $w>0$ divide the positive integrand by $w$ to make
a probability measure. Under that measure each
$|D_B W|/W$ costs at most $(Cm)^k$ times the
expectation of $H^{k/m}$ with
$H=\sigma^{-m}\exp[1/(4\sigma)]$. By Hölder their
product costs at most $(Cm)^m\mathbb E H$.
Multiplying back by $W$ restores one integral.
Since $\sup_{s\ge0}s^m e^{-s/4}\le4^m m!$,
\[
 W\mathbb E H
 \le \frac{4^m m!}{w(1)}\int f(V) f(U^{-1}V)^{1/2}\,dV
 \le C\,4^m m! W^{1/2}.
\]
Use $m^m\le e^m m!$ to obtain (1).
For (2) the scalar log chain rule adds for a block
of length $k$ at most
$\sum_l S(k,l)(l-1)!$ in absolute multiplicity,
where $S(k,l)$ counts partitions into $l$ blocks.
This is bounded by $\sum_{l\le k}l^k\le(2e)^k k!$.
The proof by differentiating products preserves
the order within each subword even when the
directions do not commute. Multiply these bounds
and use $\prod k!\le m!$.

Each further derivative of the left expression
inside absolute values in (1) is a finite linear
combination of the same kind, with total order
one greater. The same holds after expansion of
(2). All these derivatives tend to zero at the
zero set by (1). Extension by zero is smooth
by induction in any real chart. Along a coordinate
line, on each open positive interval abutting
the zero set bound the difference from zero by
the supremum of the next derivative times the
distance to an endpoint. This also treats
accumulating components.

Write $r_p^2=2-\operatorname{Tr}U_p$ and
$\kappa=-\partial_{r^2}\log W|_0$. The fitted
comparison price uses $z=\beta_{\rm bare}+2\kappa$.
After removing the constant $e^{\beta_{\rm bare}}w(1)$
per plaquette the original weight is exactly
\[
                e^{-z r_p^2/2}\,W(U_p)e^{\kappa r_p^2}.              \tag{3}
\]
Thus on a failed face one can keep a **single**
$W^{1/2}$ after any of the hits above, with no
change in the real Wilson suppression. An ordered
derivative of the Wilson exponential divided
by itself costs at most
$C^m m!(1+|\beta_{\rm bare}|)^m$ by the partition
rule or a Cauchy polydisk of radius
$c/[m(1+|\beta_{\rm bare}|)]$. This includes
the change of the extracted comparison price
when one differentiates the original density.
All derivatives here act on physical links with
the coefficients held fixed. Do this calculation
before partitioning into flags.

## 2. A two-chord decomposition on arbitrary links

At the bare level the unmodified metric is one
and the completed metric is
$(1+\varsigma d_2^* d_2)^{-1}$ on two-forms.
Here $d_2$ is the forward exterior difference.
Use $0<c_d<(1+16\varsigma)^{-1}$. For the
transported row choose the actual paths in the
prescription, including its orientation averages.
With $a=\sqrt{1-c_d}$ the flat root has the form
\[
 \ell=a\,1+d_2^*\phi(d_2 d_2^*)d_2,\qquad
 \phi(u)=\frac{\sqrt{(1+\varsigma u)^{-1}-c_d}-a}{u}.                \tag{4}
\]
Indeed the value at zero is removable. The symbol
of $d_2$ is exterior multiplication by the
forward momentum so its squared singular values
lie in $[0,16]$. Functional calculus on this
interval proves (4). The symbol is a Laurent
polynomial before applying $\phi$. A fixed
small contour around the interval persists
on a common strip by continuity on a compact
momentum cube. Fourier displacement on each
axis proves exponential summability of the
kernel of $\phi$, also after attaching shortest
paths. All constants here can be taken at
fixed index before the step ratio.

In the unit quaternion convention of [Frames §1](quaternion-frame.md)
put $k_p=\Im U_p$. For each transported row on
an arbitrary configuration, including failed
selectors, there is an identity
\[
   (\ell^U k)_p=a k_p+\sum_{\gamma:\ p(\gamma)=p} B_\gamma,\qquad
   |B_\gamma|\le b_\gamma
                    \prod_{j=1}^{l_\gamma}r_{q_j},
            \qquad l_\gamma=2\ \text{or}\ 3 .                       \tag{5}
\]
With $d_\gamma$ the complete read length, for some
$\epsilon>0$ the sum of $b_\gamma e^{\epsilon d_\gamma}$
is bounded at a row and at a fixed hit anywhere on
the support. The assertion uses no logarithm of
an arbitrary plaquette.

First transport each factor of the second term
of (4) on its own. Use the one-edge forward
connections of $d_2$ and the reversed paths
in its adjoint. On a positive unit cube with
axes $i,j,k$ use $P_{ij}$ for the face comparing
the paths $ij$ and $ji$, and $P_{jk}^{i}$ for
the opposite face conjugated back along edge $i$.
Two orders of exchanges taking $ijk$ to $kji$ give
\[
         P_{ij} P_{ik}^{j} P_{jk}
              =P_{jk}^{i} P_{ik} P_{ij}^{k}.                         \tag{6}
\]
For three factors $1+X,1+Y,1+Z$ the nonlinear
part of their product is
$N(X,Y,Z)=XY+XZ+YZ+XYZ$. Subtracting the
linear parts of (6) gives the transported
$d_2 k$ on this cube as the imaginary part of
$N_{\rm left}-N_{\rm right}$, with the arguments
of $N$ the three indicated faces **minus one**.
Quaternion norms multiply, including for
nonunit factors. This gives two or three
chords exactly, each on its own stored face.
All signs are fixed by the two path orders.
Translated, reversed or permuted cubes work
by the same identity on their oriented links.
Applying the remaining two transported kernels
of (4) preserves the estimate.

To compare with the prescribed paths, first use
the flat coefficient identity at each lifted
displacement and type, all terms there carrying
the same prescribed transport. Then change each
transport of the second term of (4) to the one
just used. Work on the cover, even for a winding
endpoint. Sorting steps by coordinate and
cancelling opposite steps uses $O((1+d)^2)$
interchanges for a path of length $d$,
and the intermediate paths have length
$O(1+d)$. Compare the two paths through their
common sorted path. A cancellation is exact.
At one interchange the difference of the two
transported arguments in the frame of the swap
is, up to sign,
\[
           P h P^{-1}-h=(P-1)h P^{-1}+h(P^{-1}-1).
\]
Here $h$ is the endpoint $k_q$ transported
along the suffix. The two factors that vanish
are therefore bounded by $r_{p'}$ and $r_q$,
also in a negative orientation. Keep the
unchanged paths in the comparison, and the two
paths of this single swap with the actual
prefix and suffix. Telescoping needs a sum
over the interchanges, not a union of every
intermediate path in one summand. Each term
has length $O(1+d)$, multiplicity polynomial
in $1+d$ and the exponential reserve of (4).
A hit at a specified site permits only
$C(1+d)^4$ possible rows. This proves (5).


## 3. Retained and failed plaquettes

Let $S=\exp((\log\log y)^2)$, $t=S/\sqrt y$,
$b=\lceil(\log y)^2\rceil$ at the bare level.
Use $\Re z\ge y/2$, $|z|\le3y$. On a retained
row $p$ the relaxed selector gives
$r_q\le t\exp(d(p,q)/r_{\rm sel})$. Choose the
reciprocal relaxation length small at the
fixed index. In a term with two correction
paths there are at most six chords and the
sum of the distances of their faces from
the root is at most a constant times one
plus the total length. Thus (5) on this
selector gives a $Ct^2$ estimate with a
remaining exponential. With $B_p=\sum B_\gamma$
the exact difference between the Wilson price
and the clipped base on this row is
\[
    \frac{a^2}{8}r_p^4-a k_p\cdot B_p-\frac12|B_p|^2 .              \tag{7}
\]
Here $|k_p|^2=r_p^2-r_p^4/4$ holds on the
entire group. If the selector fails with
$r_p\le t$, the difference is $a^2r_p^2/2$.
If $r_p>t$ it is at least $3r_p^2/8$
because the clipped price is $b_f t r_p$
with $b_f<1/8$.

For a fixed direction exponent $P$ and order
$R$ allow ordered variations of size
$t(1+d(o,e))^P$ at an edge $e$. In (5) a
positive derivative of a displayed vanishing
factor costs at least one power of $t$, with
a polynomial in the length and initial
distance to $o$. This follows by differentiating
the matrix product for the face minus one or
its inverse. The same rule applies to $k_q$.
All other transports have norm one before
differentiation, and each derivative has
at most a linear number of placement choices.
For $r_p^4$ use its expression as the product
of two squared distances in the quaternion
coordinates. Consequently all orders through
$R$ in (7) have the $t^3$ bound with the
exponential reserve and fixed polynomial costs
about the row. A selector is never differentiated.
All its nonautomatic reads satisfy
$d(p,q)\le r_{\rm sel}\log(2/t)=o(b)$,
since $r_q\le2$. This includes negative answers.

Normalize the residual collar in (3) on the
good chart. The log of $W$ is smooth there.
On a one-parameter subgroup it is even, and
$r^2=2-2\cos\theta$ has nonzero derivative
as a function of $\theta^2$ at zero. Even
Taylor expansion with differentiated remainder
through twice any prescribed order plus two
gives a smooth germ in $r^2\ge0$ to that order.
Thus $\log W+\kappa r^2$ starts at order four
and costs $C_R t^4$ including the normalized
derivatives. If a flag touches this plaquette,
use (3) as a product without any logarithm.
There are at most $24m$ such plaquettes for
$m$ site flags, at cost at most $e^{96\kappa m}$
for the residual collar before marks. At least
$m/4$ distinct failed plaquettes supply positive
price. This leaves the factor
\[
               \exp(-3 S^2 m/64+96\kappa m).                         \tag{8}
\]
The real estimates are for each complete
orientation identity, so averaging those
identities preserves them.

## 4. The short subtraction in physical coordinates

We spell out how (7) enters the initial list. For a term
with path length $d$ take the whole paths, the
nonautomatic selector region and all face reads in
its support. In the cover by balls of radius $b$ it
costs $C(1+d/b)$ balls by subdividing paths and
including the fixed end stencils. For paths of length
below a small fixed multiple of $b$, enlarge to a
common rectangular hull of radius $C b$. The side
threshold is chosen to lift all enlarged short hulls.
Split the selector times an entry into the good
indicator on this support times the entry, plus
the difference times the entry. In the latter
case some flag is present and when the entry is
used the selector still holds. Thus (7) proves
the bound in value on the actual failed support.
The long terms, including the corresponding
initial cubic and quartic paths of
[Stationary input §3](stationary-input.md),
cost in the good norms and in the attachment
hit estimates
\[
                 C(1+b)^C |z| t^3 e^{-c b}.
\]
For any fixed cover exponent the factor
$\exp(C d/b)$ fits by increasing the onset.

For the short terms the quartic subtraction is
needed in the **sum over translates**, not
necessarily on a single plaquette. Here are the
details of the conversion. At a fixed anchor
use an axial gauge in the lifted hull. A link
in that gauge is a product of $O(1+b)$ based
face holonomies by sliding the final edge to
its ordered position. Each holonomy can be
written in its local frame as
$\sqrt{1-|k|^2}+k$ in quaternion notation.
The conjugations needed in this formula use
the same axial paths. Equivalently, reconstruct
the gauge-fixed links recursively from the
plaquettes in axial frames, using the strip of
faces with the earlier coordinates fixed at
the origin of the strip. Each recursion solves
for the next transverse link along a direction
whose links are already one on that strip.
This gives products with a polynomial number
of factors at fixed dimension. Consequently
the analytic expression of each short invariant
row in transported curvatures has a radius at
least $(C(1+b)^C)^{-1}$ and coefficients of
each fixed degree bounded polynomially, with
the actual path weights. The curvature form
of (7) has valuation at least three. Conjugating
a vanishing factor does not lower this degree.

At degree $j=3$ and then $4$, translate the
last argument to the origin. Changing the base
path to a common one multiplies an argument
by a relative holonomy. Subtracting its identity
raises the degree by one, by the same adjacent
swaps as in §2. Keep the added term, in
particular at $j=3$. The resulting leading
tensor $T$ in $j$ two-form slots has range
$C b$. Its image on independent link inputs
is $\prod_{\nu=1}^j i_\nu T$, where the last
momentum is the inverse product of the first
$j-1$ and $i_\nu$ is contraction with the
corresponding forward difference. For $j=3$
this image is bounded by $C(1+b)^C e^{-cb}$
in absolute Laurent sum. Indeed the full
unmasked Wilson price is matched through
degree four by Stationary input §3, (7) was
an exact difference of prices, and the
omitted path tails have this bound also in
ordinary logarithms. Coefficient recovery
uses the unique short lift in the admitted
period. A polynomial loss for the number of
short displacements is harmless.

Apply the constrained lift and null decomposition
of Stationary input §3, in the form of
[Curvature elimination §§3–5](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Step6-gauge-curvature-elimination-actual-root-remainder-dec30.md).
They give
\[
         T=T_{\rm small}+\sum_\nu i_\nu T_\nu .
\]
Here $T_{\rm small}$ has the same image and
is still exponentially small with polynomial
allowance. Each $T_\nu$ has one three-form
slot and polynomial cost, with range $C' b$.
For a finite Laurent polynomial the geometric
division of a monomial difference costs at
most the magnitude of its exponent in absolute
coefficient sum. Only a fixed number of
divisions and changes of variables are used,
so this assertion does not require a
period-dependent inverse difference bound.
A contraction in a nonlast slot gives a
translated forward difference on its face.
For the last slot translate the entire row
back after shifting that slot, which produces
the inverse shift of all relative arguments.
In both cases connect the shifted face by
the respective edge. The extra path differences
raise degree as just proved. The transported
difference in the three-form slot is exactly
the cube combination of (6), with at least
two factors vanishing at the identity. This
raises the degree also in that slot. Each
identity holds on the lifted hull and is
applied with each orientation and its true
translates.

After the cubic conversion the new degree-four
image is again exponentially small. All
unsuppressed raised terms are present, and
the extra cubic kept at small coefficient
has fourth jet of at most polynomial times
that coefficient. This proves the assertion
by subtraction from the original fourth-jet
match. Applying the same procedure one more
time leaves degree at least five plus small
terms of degrees at least three. An enlargement
or shift of a good support from $X$ to $Y$
uses the decomposition into its part on the
common enlarged good domain and a remainder
on the original domain with a failed test
in the union. This applies **also** to the
translations in the last-slot identity.
All remainders keep their original paths and
the union of the decision reads, with cost
$C(1+b)^C |z| t^3$ in the sum at a hit.
There are finitely many enlargement stages.

In each differentiated term the actual arguments
in the good rectangle have size at most
$C(1+b)^C t$, including all their positive
normalized derivatives through fixed order.
Taylor's formula for the analytic remainder of
degree $j$ with $i$ argument strikes supplies
$t^{(j-i)_+}$ times polynomial costs, and the
argument derivatives supply $t^i$. The bound
is thus $C(1+b)^C t^j$ through the whole
prescribed order. Together with (3) this proves
the following initial regular bound at fixed
orders and fixed cover reserves,
\[
         C(1+b)^C\{ |z|(t^5+t^3e^{-cb})+t^4\}.                      \tag{9}
\]
The exponent uses the negative of the
remaining Wilson price and the positive
logarithm of the residual collar. Its scalar
entries have zero value and Hessian at flat.
The gross attachment bound
$C(1+b)^C(|z|t^3+t^4)$ tends to zero faster
than every inverse power of $1+b$.


## 5. Local effect of the microscopic variations

Use the actual flag components of Startup §§3–4,
including the repair and selector halos. All
failed candidate tests of a row are within
$o(b)$ of it, so that row has a single owner.
The full occupation change in that argument
costs $\exp(C_h(1+b)^4 m)$ for $m$ flags
before the original energy gain (8). It uses
the grouped finite power sign expansion and the
two ordered lists of [Regions §§1–3](../overlap_adjoint_20261205/overlap_occupied_regions_dec24.md).
This remains the same prescription after the
relative tree correction at the next transfer.
There is no rectangular compression between
different levels in the bare repair.

For a fixed coefficient of an iterated
[Ward operation, (1)–(4)](ward-density.md)
group hits on the physical product **before**
extracting (3), placing every differentiated
plaquette factor on its original unoriented
face. In the gauge part, repeated derivatives
of a single $W$ satisfy (1) directly. If using
products of force representatives apply
(1) or (2) in the very same group. At each
fixed number $j$ of hits the number of
plaquette choices near the prescribed links
is at most $6^j$ before Leibniz assignments.
With all hits on a failed component the
additional bound is $C_j(1+y)^{C_j}$ for
these coefficients. In particular for
any fixed $j$ it fits into an arbitrarily
small fixed fraction of the suppression
in (8) when $m\ge1$. For the differentiated
Wilson part alone a single hit on a weak
plaquette costs $C|\beta_{\rm bare}|t$
by tracelessness. A hit on the good collar
log costs $Ct$ and on the compensated collar
log $Ct^3$ in unscaled link units.

For the gluino density a derivative of
$D$ has two ends even when its insertion
in the exponential has not yet saturated
any modes. The grouping of
[Rooted germs §5](rooted-germs.md) at the
bare width also works on the whole bare
support in value. For a fixed order of
differentiation strike the actual grouped
blocks of $T^k$ before any absolute value.
At most $j$ blocks lose their geometric
gain in an order-$j$ derivative of a product
of $s$ blocks, with at most $C_j(1+s)^j$
choices. The fixed stencils have bounded
derivatives independently of the period.
At least one struck block meets a prescribed
link for the derivative term. Summing the
remaining path from that block toward both
ends, with a reduced exponent, gives the
full two-end sum at the link. A return
to a trace or a deletion against another
slot imposes an equality and cannot increase
the absolute sum. This argument uses the
smooth extension on deleted tests in
[Rotation §2](../overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md).
It agrees with the physical derivatives
by continuity from the interior of the
support. A derivative of the Grassmann
exponential retains that exponential times
a polynomial, so no derivative of a chosen
basis of exact zero modes is involved.

All complete link reads at a failed
component still cost its original energy
factor with a smaller exponent for fixed
numbers of these hits. In particular
multiplication by the large-support
occupation bound, fixed powers of $1+y$,
and the number $\exp(Cm(1+\log(1+b)))$
of possible rooted groups leaves
$C e^{-c S^2 m}$. The scalar attachments
in §4 obey the same small absolute hit
test as the ones in Startup §4 and can
be summed there with these margins.
This estimate is in **bare local units**
before the physical powers of the mesh
and the full position sums of a smeared
source. Neither suppression of an entire
signed topological sector nor vanishing
of a renormalized contact follows from
it. Those require propagation of the
marked columns with their subtractions.
