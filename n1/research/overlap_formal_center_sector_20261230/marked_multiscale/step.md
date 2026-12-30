# An anchored step on the deck quotient

Use the [input list](README.md) and [local argument](local.md).
All estimates here are prior to the last pairing. We give a proof from
the individual unmarked estimates specified there. In particular an
estimate of a neutral output log alone would be too late for this proof.

## 1. Coefficients transported by the fixed step

Use finitely many distinct labels, with no restriction on that number.
A label squares to zero and has the parity of its word. An entry in
the regular exponent or in an assigned exceptional packing has total
even parity. Set the external degree equal to one per original odd
mark and two per original pair mark, independent of surviving slots.
Use radii $r_j\ge0$, first treating positive radii and then continuity.
For a specified step from $s+1$ to $s$ take
$$
 D=\sup_o\sum_{i:\,\mathrm{root}(i)=o,\ M_i\ne\emptyset}
       e^{2n_{b_{s+1}}(X_i)} c_i\prod_{j\in M_i}r_j .                 \tag{S1}
$$
This is A/division_connected (1). Use the connected physical cover
count, including tests and negative data as in local §1. Keep every mark's parent
inside, using the first label in a fixed order as anchor, also for a
newly extracted constant. Use the component cost of division_local
§1 with the actual branch assignments. On a regular entry this includes
up to six normalized gauge derivatives (directions with growth
$(1+\mathrm{dist}(o,e))^2$ times the scale size), profile restrictions,
the second moment of the farthest slot and $h_*$ per slot. Use the
assigned value norm including slots on exceptional entries. On an
extracted scalar take its absolute contribution on its support.
Every short regular marked scalar, cover $n$ with $n^3<L$, vanishes at the
identity in a lift. There is no such requirement on the other entries.

Apply the original steps coefficientwise. The source factors are on
the **left** of the input. In the ordered expansion use the raw list,
projected input list and comparison list of division_sites 122–159 and
occupied_regions §§1–2. Keep the permutation when freeing source
labels. Each term, also on assigned sets with their transformed
Haar frames, is a singlet including its slots.
On a cut this means the transition law for a whole tensor, with any
test spin sign included. Apply all common functions of the gauge
field, empty scalar, graph, fitted wave and array adjustments unchanged.
In particular the A flow is computed with the source variables set
to zero. Products respect disjoint unions of label sets. The absolute
coefficient sum is submultiplicative.

Here is a charge check also for a component that winds. Repair changes
are grouped by joining all changing links in one plaquette. Each
intermediate corrected face equals one endpoint face. Thus the bare
rank test applies on the whole bare support and the band homotopy
applies where required on the smaller repaired support, as specified
in README. On this support each consecutive pair of dressed states
has the same number modulo four. If a comparison $Q$ takes one to
the next then so does the average of $i^{j\hat n}Q i^{-j\hat n}$
over $0\le j<4$, with $\hat n$ the number operator. Hence one can
project each change separately and use occupied_regions (1) before
the marked polynomial. The spectral phases here are unit phases.
The original priority reads, including absences, stay in the support.
On extended branches use projected bounds and the source cutoff
extensions, with no ket equality required outside the physical domain.
Unmarked graph and wave insertions are neutral. Every contraction
removes opposite charges and each open end has its original charge.
Thus $o$ original odd marks of sign $\sigma$ and $f'$ pair marks of
sign $-\sigma$ produce charge $\sigma(o-2f')\pmod4$. This includes
comparison reductions and products at mutually dependent sites.
In particular every nonempty extracted scalar has degree
$o+2f'\in4\mathbb N_{>0}$. No inverse of a plus pairing has been used.

## 2. Coefficient sums at all orders

We detail the changes to the component estimates in
occupied_components 337–576 and division_connected 164–265. All
constants called $p$ below can increase a fixed number of times and
are bounded by $C_{L,h_*}(1+b+S_y)^C$. Thus $p g_y\to0$. At birth large
raw functions may additionally cost a polynomial in $1+y$ per mark.

**Matching.** Start with surviving products. Form the projected incoming
product in the formal exterior algebra on intact data, before any
separated-branch extension (occupied_integrand 117–144,162–184).
No off-domain extension of a projection is assumed idempotent. In the projected input
and raw lists separately the signed physical coordinates are distinct
by the exterior relations (the two raw chiralities have disjoint
spin spaces). In the *entire* ordered comparison list reduce to
antisymmetric symbols. Join the supports of equal coordinates before
reduction, including those subsequently deleted. At one coordinate
with $q$ occurrences allow the deletion choices and $2^q$ loss of
occupied_regions 86–101, assigning a retained sign to its first
representative. This leaves at most one instance per signed coordinate
in that list. Use the antisymmetrized internal comparison contraction
and the ordered cross contractions.

Order the distinct keys by list, sign, physical site, spin and color.
Direct each contracted pair upward. Record at the sender the full
target key and the contraction summand, with all its attached reads.
Record acceptance once at the target. This ordering is only
for the code. Wick signs and the choice of ordered contraction still
use the original order of the word. Keep the sender's entire path
through the intersection test. Every other position records
an open summand. Recover the matching by testing for a unique
acceptor of the specified key. A sum over deck lifts is a kernel
sum for that key. Isometric diagonal signs on this quotient do not
create new physical partners. [Slots.lean](Slots.lean) proves the
finite injection and product upper bound, including an example where
erasing the list loses matchings. Nonnegative real weights follow
from the finite natural bound by rowwise clearing of denominators
and continuity. Infinite kernel sums use increasing finite subsets.

With the incoming $h_*$ allowance, an open costs $s_L\le C L^{-3/2}$,
a sender $b_L/(u h_*^2)$ and an acceptor $u$, by the kernel inputs
in README. Take $u=\sqrt{b_L}/h_*$ with $b_L\ge1$. At large $h_*$
the resulting sum is at most $C' L^{-3/2}$ per projected input slot.
Raw letters at birth cost a fixed additional $h_*$ per letter.
Comparison slots and reductions use the original simplex majorant
$\exp(C_L h_*^2\sum |S_j|)$ on the changed regions as in
occupied_regions (3). For $m'$ seeds, the change size
$\sum |S_j|\le C_L(1+b)^C m'$ and the placement costs fit a reduced
$\exp(-c_L S_y^2 m')$ after delay by occupied_components 417–433.
At most six differentiated kernel factors can
lose these prices, with fixed-order polynomial placement and moment
costs. Only **after** this encoding may one omit partner restrictions
and sum independent positive choices. Similarly use the raw per-flag
bound of local §3 before relaxing tag restrictions. In particular
there is no count of permutations of marks multiplying the open or
contracted estimates.

**Hits.** A hit is a cost sum over supports containing a given
physical site. A size $n$ input hitting there has at most
$C(1+b)^4(1+n)^4$ possible anchors. At exponent one its hit is
therefore bounded by $pD$. For paths to a hit sum back to the base
with a fraction of the length exponential. A base enlargement uses
the volume of its neighborhood. More explicitly the projection and
attachment estimate of division_local (3) costs at most
$C(1+n/L)+C d'+C D'/b$ output units for $d'$ decorated slots and
total genuine attached length $D'$ in the step convention.
The tags of a marked occurrence add no separate support distance.
The output exponent and any fixed spare units are covered first by
large $L$, then $h_*$ and the delay. In recovering the new anchor
a distance $l$ costs at most $(1+l)^2$ per normalized derivative
direction and for the farthest-slot weight. The total distance is
bounded by a fixed multiple, depending on $L$, of $(1+b)$ times the
sum of the covers, slots and attached lengths plus one. There are
only six directions, so spending a fixed fraction of the spare
exponentials leaves a factor $p$. Products of profile tests use
restrictions, with no differentiation once per label. The same
argument covers the union marginal score (B1) at birth with an
additional polynomial allowed.

**Connected sums.** Include the supports of deciding tests throughout.
Apply the independent-component expansion of local §1, then the
intersection logarithm (N §12.2) and restoration of exclusions.
At each stage let $R$ bound the undistinguished hit with one spare
cover unit, and $R'$ bound the summed distinguished vertices with
this reserve at the requested anchor or hit. Rooting at a distinguished
vertex gives at most
$$
       R'\sum_{k\ge0}\big[4(2b+1)^4 R\big]^k .                       \tag{S2}
$$
Indeed take the tree bound for connectivity (the Penrose bound for
the intersection cumulant), root, and charge a child a site in its
parent. For $j$ children the cover power $n^j$ costs at most $j!e^n$.
Child order thus passes to plane trees, at most $4^k$ shapes,
with the remaining permutations canceled by the exponential divisor
$k!$. The same estimate with a fixed constant holds after spending a
fractional reserve $\eta$, by replacing $4$ with $4/\eta$ since
$n^j e^{-\eta n}\le j!\eta^{-j}$. A selected packing incident to excluded regular
clusters carries their attachments. A freed failed test requires an
actual supplying flag and the prescribed full coverage of
occupied_components §5. Use the reduced seed and distinct-tail
reserves there. They are retained on actual assignments before
independent summation, including if several marks read one tail.
Use each ordered ratio label at most once before the product
estimate N (10.27), with tail grouping as in N (12.4).
On a component with a mark choose an incident mark as distinguished.
The projected anchor belongs to its recorded output support.
The bounds also apply to scalar values. Terms of a changed mask
can be estimated before cancellations on their original good supports,
as detailed below.

To spell out uniformity in the label count, rescale every **occurrence**
bound exactly once at input, keeping its powers through all
subsequent stages. The multiplier is $\delta/D$, omitting the zero case, for
$\delta=c(1+b+S_y)^{-M}$ with $M$ a large fixed number.
At birth replace $D$ by the per-fine-anchor sum $D_{\rm in}$ of
coefficients including radii but excluding stencil functions and
letters, and use $\delta=c(1+y)^{-M}$ instead. Local §§1–3
pay all additional held arguments and stencils with this choice.
Unmarked genuine small vertices have hit $\le p g_y$, or the
reserved exponential for seeds, long tails and companions.
The rescaled marked hit, even with the fixed polynomial losses,
can be taken smaller than any prescribed fixed inverse power of
$1+b+S_y$. This follows successively through the finitely many
uses of (S2) since at ratio at most $1/2$ each costs at most twice its
initial distinguished bound. At a new hit sum distinguish a covering
vertex and use a spare unit to return to that site. Choose $M$ to
absorb the sum of these fixed polynomial exponents and the ratio
thresholds. This does not rescale the unmarked flow.

Bound the rescaled sum and $\delta^{-1}$ by $P$ of the respective
polynomial types. Restoring $m$ powers costs at most $P(PD)^m$.
For multilinear inputs, share the allowance equally among $m$ unit
types and divide the all-distinct coefficient by $m!$. The added
factor is at most $m^m/m!\le e^m$. Thus for $m\ge2$ one obtains
$p_0^{m-1}D^m$ with $p_0=e^2 P^3$ (enlarge $P\ge1$).
With $p_s=2p_0$, the sum of nonlinear active and fresh scalar
costs is at most $p_sD^2$ if $p_sD\le1/2$.
At birth all $m\ge1$ cost at most $(P_{\rm raw}D_{\rm in})^m$
with $P_{\rm raw}=eP^2$. These estimates permit independent radii.
They also permit explicit site labels for the local commuting pairs.

## 3. The linear estimate without the polynomial loss

Prescribe a single incoming occurrence at a specified child root.
Keep its cost with the input exponent two. In (S2) each extra
unmarked small vertex gives an aggregate error $p g_y$ relative to
the distinguished input. Indeed the sum starting with $k=1$ costs
at most twice the ratio, also when a fixed polynomial pays for the
distinguished hit. In a nested estimate apply this at the first
stage having such a vertex. A seed, companion or assigned exceptional
occurrence has the compulsory reserve of §2. Tails above $c_L b$
cost $p e^{-c'_L b}$. For the kernel change at the fitted wave,
use the separate fixed kernel disk of occupied_wave 208–224.
The decoration proof of §2 works on its circle, with doubled open
bound and enlarged $b_L$. Cauchy on each such expansion gives
$p|\zeta_s|$ for the change including the principal singleton, with
$|\zeta_s|\le C w_s/(L h_*^2)$. Additive wave occurrences use
their own small-vertex estimate. These are all $o_{L,h_*}(1)$
after fixing $L,h_*$, even with any of the fixed polynomial losses.
No variation of a gate or of a fitted parameter with the source
is taken.

There remains the regular zero-wave singleton of occupied_inherited
(2), with its fixed interior profile. Write $d'$ for its slot count.
Use the twice-weighted open row of inherited §2 on the quotient.
Physical distances are bounded by lift distances. The farthest-slot
moment is controlled by its input value and the open row moments.
A displacement $l$ projects to at most $1+l/L$ in max distance,
and the new weight is at most $C(1+l)^2\prod_j(1+l'_j)^2$
for open distances $l'_j$ and old farthest distance $l$.
On long supports use N (10.30) patchwise with the same physical
anchor, marginal and full direction array.
The per-slot expression of §2 with these moments bounds the leading
cost before the old cover weight at a fixed output exponent $A_*$ by
$$
 C_{A_*}\exp(C A_* n/L)(C_{A_*} L^{-3/2})^{d'} .
$$
Indeed projection shrinks the input distances and the attached
weights have the preceding cover bound. First take $L$ large and
then $h_*$ so even a fully contracted pair costs $\le L^{-8}$
in the send estimate. For derivatives use the old coefficient norm
and normalized sensitivities in inherited 73–178. Positive derivatives
of smooth kernels or densities have the small $t_y$ factor with
fixed polynomial losses, absorbed by the spare weights and delay.
Only six factors can lose an end price. If $n^3\ge L$, spending
the old reserve gives $C L^{-6}$ even with zero slots. More generally
$d'\ge2$ even gives $C L^{-3}$ and $d'\ge3$ odd gives $C L^{-9/2}$.
There is no sum over choices of input sites in these estimates.

For the remaining cases $n^3<L$, $d'\le1$ use the local argument of inherited §§3–4 and
division_linear 117–168. Fix the output axial gauge and Gaussian
rotation at the evaluation point. For one slot include fine transport
to the root and its inverse on the adjacent kernel, with all their
reads, guards, tree halos and Gaussian arguments, already in the
principal and companion split. Choose coordinate-monotone paths in
the lifted rectangle. Cut genuine kernel lengths at $c_L b$.
All projected short supports, guards and short paths fit an injective
lift of a common ball $B$ of radius $C b$ about the parent. The
preimage with its enlargements also lifts by the minimum side.
Move masks by
$\chi_X f=\chi_B f+(\chi_X-\chi_B) f$.
The second term, on its own good support, has rough hit $\le pD$
and a failed test in the enlarged ball. Its restoration uses the
assigned flag gain of §2. Make all cancellations in the first term
on one fixed domain. These frame paths
of length $O(n b)$ have projected length $O(1+nb/L)=O(b)$ and are covered
by the same ball. They are not required to have the kernel length
decay. Change to the varying fine gauge of N (13.6) only on
the transported tensor on unrepaired guarded links and undo its
residual rotation at the root explicitly. The adjacent end stays in
the original slice. This avoids any demand for invariance of the
block map under a fine gauge at the coarse roots. In the anchored frame
the transports and residual rotations differ from identity
by $C_L(1+b)^C t_y$ through six normalized derivatives using the
local chart bounds.

For precision, the local response used here is N (13.6)–(13.11)
with the weighted directions of inherited §3 and division_local
302–350. In the fine normalized chart the deterministic linear
response has size $C/L$, constant in position modulo $C/L^2$,
in the rooted direction bounds. The constant is a constant vector
potential, with an independent Lie vector per direction. These are
patch Taylor estimates of the **unmarked** linear interpolation.
For a cut choose the fixed lift centered at the root and extend
the chart directions for the linear interpolation as there. The
local Taylor coefficients read the same flat rows. Remote images
or extensions beyond the guarded margin cost $C_L(1+b)^C e^{-c_L b}$
by the exponential kernel tails with the direction weights.
Noise in the argument and first response costs
$C_L(1+b)^C S_y^{-1}$ times fixed Gaussian polynomials. Higher
sensitivities, frame and nonlinear errors have the small $t_y$
factor up to fixed polynomials. Use the interior profile and the verified
interpolation
paths of inherited §3. Scale noise to zero at fixed coarse field,
interpolate the result to the deterministic response, then take
the radial path of the deterministic response. N (13.9) converts
the input norm to log coordinates $\exp(t_y u)$ on these paths
through order six with constants independent of $L$. Noise
replacement requires one extra derivative only at orders zero and
one for a slot, zero through two for a scalar. The
constant-integral profile deficit costs $p e^{-c_L S_y^2}$.
Here $S_y$ grows faster than every power of $b$.

* For one slot the transported coefficient $F$ is an adjoint
  covector at the root. An arbitrary constant rotation of the lifted
  patch can be defined on its injective image and extended by deck
  conjugation, with arbitrary values elsewhere. All tests used
  inside are covariant. The deck centralizer need not contain this
  rotation. Hence $F(0)=0$. An infinitesimal gauge with potential
  linear in position, zero at the root, generates an arbitrary
  constant vector potential at zero, so $DF(0)$ kills such potentials.
  Taylor's formula gives $C/L^2$ at orders zero and one, using the
  nonconstant part once or two responses. At higher orders use at
  least two first sensitivities or the small errors directly. The
  open factor gives $C L^{-7/2}$.
* For zero slots $F(0)=0$ by the input condition and $DF(0)=0$ by
  color invariance. Differentiate $DF(A)[\delta_{\rm gauge} A]=0$
  at zero. The term with $DF(0)$ drops, so the Hessian kills a
  constant vector potential in either argument. Through order two
  the deterministic quadratic term costs $C/L^4$ by removing both
  constant parts. The remainder including differentiated arguments
  costs $C/L^3$. At orders three through six use three or more
  first sensitivities on the actual integrand or a small error.
  This only uses derivatives through six.

The Taylor constants for these leading powers are fixed before
$L$. Delay-dependent losses above may all be taken below $L^{-10}$
after fixing $L,h_*$. No constraint on an affine-pair Hessian or
reading at zero momentum of a two-slot term enters. For every short
output scalar use
$\chi f=c+\chi(f-c)-(1-\chi)c$ with $c=f(1)$. Keep $c$ on the
recorded support in the scalar exponent. The last term goes to
packing with an actual failed test and the estimates of §2.
Long outputs keep their original masks. As in
occupied_components 67–72, all-good regular outputs at fixed profiles
are functions of the links alone. The stencils use the physical
links, the extra branch data are integrated on regular output, and
repair tags of the new level occur on assigned exceptional sets.
Thus $f(1)$ is a number independent also of the remaining tags.
Any term still referring to such a tag must remain assigned. Thus the short-scalar
condition is preserved for the next step.

Summing the prescribed costs over at most $L^4$ child roots yields
the linear bound for active plus fresh scalar costs
$$
             C L^{1/2}D_{\rm odd}+ C L D_{\rm even}.                 \tag{S3}
$$
The constant is independent of the period, depth and label count.
Together with §2 this gives the H2 step for these marked arrays
under the individual unmarked assumptions. Earlier extracted scalar
polynomials commute outside every subsequent step.
