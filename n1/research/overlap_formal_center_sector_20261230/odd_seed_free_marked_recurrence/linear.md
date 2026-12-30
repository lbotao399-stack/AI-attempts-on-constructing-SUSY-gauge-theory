# The active linear map on the common lift

Use the domain, constants and conditional inputs of [README](README.md)
and [sources](sources.md). The statement here is at **one child**,
before changing radii or counting child sites. The incoming argument
is the actual marked exponent and packing increment. A linear term
has one incoming occurrence. That occurrence can already carry many
external labels.

## 1. A norm that distinguishes transmission from extraction

Use the assigned physical branches, the first-label anchor and the
cost of A/division_local §1 and Marked/step (S1), with cover exponent
two. The root of an output is always the projected first label.
Retain every microscopic position in the monomial. For a short
regular support $n^3<L$ the lift includes every read, the indicator,
and its incident faces. Use

* the **value** norm, including the farthest-slot squared weight
  $(1+d_o)^2$, $h_*$ per slot, and the prescribed cover and
  coefficient sums,
* separately, the same six regular derivative norms for whole
  direction arrays bounded in physical lattice units by
  $\tau(1+d(o,e))^2$ at link $e$, with the tests fixed,
* just the assigned value norm with the required flag weights
  for exceptional terms.

Take the sum, or the maximum within each fixed derivative test followed
by the same absolute sums, and denote the full active cost by $A$.
Use a fixed convention throughout. The short scalar after extraction
is zero at local identity. No Hessian condition is imposed. A fresh
field-independent scalar costs its absolute value with the original
record and output cover exponent. It is never an active input.

Count centered ordinary letters as degree one, each contact or pair
in [physical](physical.md) as degree two. Parity of slot count
agrees with degree. At degrees $m=1,2$ call a regular short input
with exactly $m$ slots low. Let $V$ be the full cost of the rest,
including the **active zero-slot remainder** for $m=2$. For low
terms let $J_+$ be the derivative part from orders $2,\ldots,6$
at $m=1$ and $1,\ldots,6$ at $m=2$. Thus $J_+\le A$. At $m=1$
the value and first derivative remain in $A$.

Let $P$ be the sum of norms of the low readings of
A/division_insertions 115–190 at this root. Use the $h_*$ or
$h_*^2$ specified there. No cover exponential is put on $P$.
The reading uses the **whole** ordered tensor of a fixed low entry,
summed over its slot positions in the signed lift. It may also
be kept separately for each incoming record and resulting common
ball. Use no cancellation between records, different anchors or
external monomials. For $m=1$ it is the first derivative at local
identity on the unit-edge integrals of the radial potential of a
constant curvature in normalized logarithms, paired with a constant
band test. For $m=2$ it is the alternating constant band test on
the value at identity. Retain all spin directions, both charges
and the neutral pairs. Give the finite tensor coordinates their
fixed absolute norm. Root-frame and sheet changes act by the
stated common color contractions and spin signs, with no scale
dependent basis change. Then $P\le C A$. This follows from the
direction weights, the slot weights and the bounded test matrices.
A constant test is a local Taylor reading, never an assertion of
a physical zero momentum.

Use $w_1=7/2$, $w_2=3$. Primes below are **active** costs after
one linear step multiplied by $L^{w_m}$, and $U'$ is the similarly
scaled fresh scalar. With $H=\max(1,t'/t)$, $t=\tau_{s+1}$,
$t'=\tau_s$, $y=x_{s+1}$, $g=y^{-1/2}$, we obtain
$$
 \begin{aligned}
 A' &\le C P+\delta A+ e_s A,\\
 P' &\le H P+\delta(J_++V)+e_s A,\\
 J_+' &\le\delta(J_++V)+e_s A,\\
 V' &\le\delta(J_++V)+e_s A,\qquad
 U'\le C A,\\
 \delta&=C/L,\qquad e_s=C_{L,h_*}(1+b+S_y)^C g .
 \end{aligned}                                                    \tag{1}
$$
Take $b$ the larger of the two cover scales. Leading constants
are fixed before $L$. The error polynomial can be enlarged finitely
often after $L,h_*$ are fixed. At higher external degrees only
$A'+U'\le CA$ is needed, using $w_1$ in odd parity, $w_2$ in even
parity. The estimate on $P'$ for low to low is the main improvement
over applying A/division_linear (1) as an inequality. A fixed
$C/L$ leakage from all of $A$ into $P'$ would still compound at
every scale.

## 2. Separation at fixed child

The linear terms with additional small vertices, long steps,
wave changes or exceptional assignments have cost $e_s A$ in
(1) by [connected](connected.md). Keep all comparisons and tests.
For the remaining principal singleton use A/inherited (2). Its
only Wick choices are opens and internal contractions. At zero
wave complete the projection and kernel lengths through $c_L b$,
keeping the signed tails as errors. Their discarded rate
$C_{L,h_*}(1+b)^C e^{-c_L b}$ fits $e_s$. Use Rows (12)–(15)
including both moments, and the ordered two-sided contraction sum
$b_L$. Choose $h_*$ large enough that the cost of a contracted
pair with its cover overhead is at most $C L^{-8}$.
This is the same fixed margin as in A/division_linear 103–120.
For a long support, the old unused cover gives $C L^{-6}$.
With $k$ slots the ordinary undifferentiated estimate before
paying the old cover is
$$
 C \exp(C n/L)(C L^{-3/2})^k .
$$
A positive normalized derivative on a kernel or the density costs
$C_{L,h_*}(1+b)^C t$ with Gaussian and size polynomials.
There are at most six such losses. On long supports use the
patchwise guard bounds N (10.30) and spend extra cover slack.
On short supports all distances are polynomial in $b$ at fixed
$L$. Thus odd $k\ge3$ or even $k\ge4$ cost $\le C/L+e_s$
in the scaled estimate, including all output norms. A full scalar
contraction is also covered. These arguments pay the high-slot
and long part of $V$.

For $k\le2$ on a short support use the common ball of
A/division_linear 123–155. A projected diameter
$O(1+nb/L)$ and the short kernel paths and guards fit a ball
of radius $C b$ and bounded cover, short for sufficiently large $L$.
Use N (126.17) *before* cancellation. The failed-mask terms keep
their original domains and are charged under the explicit Hard
hypotheses. On the common domain sum the complete numerical output
for this tensor including the slot positions, with any tail
completion used for a numerical test reversed again. This is one
regular tensor on that ball. Only the original finite-domain
expression is stored. In particular the principal open output
of a low entry is again low.

Before splitting the principal and companion terms include even
off-support guards, halos, tree and Gaussian reads of both paths and
their inverses as in A/inherited 214–241. Transport each of the at
most two slots to the original root on
a lifted coordinate-monotone path, inserting the inverse on the
adjacent kernel. Include both paths and entire deciding reads in
the common ball. Each has length $O(nb)$ before projection.
The proof of Rows/guards (G1)–(G4) applies simultaneously. The
extra path lies in the same rectangle, its variation uses the
sum of its link velocities and it contributes a bounded unitary
and $C_L(1+b)^C t$ errors. No additional field changes occur.
Fix the output axial gauge and noise frame at evaluation. Use
the varying gauge of N (13.6) only on the smooth fine coefficient,
undoing its residual rotation at the root. All derivative paths
are the protected noise segment, deterministic interpolation
and radial segment of Rows/guards. The gauge law, adjacent kernel
and coarse roots are left in the evaluation slice.
For the present odd backgrounds the lift has central deck changes
and AP spin signs. A gauge on the patch extends to its physical
sites. This permits the local rotations and gradients below even
when the whole odd torus admits no flat field.

## 3. Derivatives on the guarded paths

Suppress slot weights momentarily and write $F(w)$ for the smooth
transported tensor in fine links $\exp(tw)$. Put
$P_L=C_{L,h_*}(1+b)^C$ here, excluding powers of $S_y$.
For norms of whole anchored direction arrays the deterministic
argument $Y_0$ and its first responses have the split of
Rows (G5) into constant, linear and remainder of sizes
$C/L,C/L^2,C/L^3$. Higher responses cost $P_L t$. By (G4)
the true argument differs by $P_L(t+S_y^{-1})H_Z$,
where $H_Z=(1+|Z_I|)^C$ may increase a fixed number of times.
**Positive** responses differ only by $P_L t H_Z$ at fixed $Z$.
The noise is linear at first order and its velocity is zero
there. Integrals of $H_Z$ cost $P_L$ by the marginal bounds.
The principal density has bounded absolute mass,
normalized integral one before the profile and a profile
deficit $\le P_L e^{-c_L S_y^2}$. Its positive derivatives
cost $P_L t H_Z$. Use the interior profile as in A/inherited,
separating large-coordinate components before these estimates.

For a low tensor and $j$ counted by $J_+$ the conversion of its
derivatives satisfies on these paths
$$
                  \|D^j F\|\le C J_+ + P_L t A .                  \tag{2}
$$
Here and below the corresponding costs are taken on the entry
before summation. The term with $j$ separate first velocities
uses that derivative order. A joint velocity of order $l\ge2$
at a link costs $C[t(1+d_f)^2]^l$, where $d_f$ is its fine
distance from the root. Relative to a single allowed direction
it contains $P_L t$ because the short lift has bounded polynomial
diameter. A differentiated transport also has this small factor.
The same conversion back for normalized output tests creates
only $P_Lt$ errors at lower orders. The chain rule uses at most
six whole arrays, without a factor for the number of links.
For an active scalar use $C V$ instead of (2).

A root-fixed pure gradient gives $DF(0)[\nabla\omega]=0$.
Differentiate the identity for the infinitesimal gauge with
parameter $t\omega$ at $w=0$. Each derivative of the gauge
vector in the logarithmic chart gains $t$ by the group product
rule. The potentials for constant or curl-free affine directions
grow at most quadratically, and all other directions here have
the anchored bounds. Thus through order six, with one such
gradient argument, a derivative at zero costs $P_L t A$
(or $P_L t V$ on the scalar). The root-fixed transport removes
endpoint actions. This uses A/division_linear 324–351 and all
the gauge arguments of the entry. Invariance of a scalar gives
$DF(0)=0$ by the absence of invariant adjoint vectors. A
one-slot coefficient has $F(0)=0$ for the same reason.

Here is the detailed power count, before the adjacent open factors.
Leading powers use only deterministic responses, with the errors
just listed.

* For the active scalar, Taylor expand $D^j F$ through order $3-j$ for
$0\le j\le 3$, with the fourth differential in the remainder. Both
value
  and gradient vanish at zero. An order-two or three term
  there has no leading constant direction, hence costs at
  most $C L^{-4} V$. The fourth-order remainder uses four
  responses. From order four through six use first sensitivities
  on the actual argument, or a higher-response error. At the
  lower orders replacing the argument by $Y_0$ costs
  $P_L(t+S_y^{-1})V$ by one extra derivative. Absorb
  $P_L/S_y$ below $L^{-4}$ by delay. After rescaling by
  $L^3$ this pays the remaining part of $V$ in (1), including
  the new scalar subtraction.
* For two slots separate the exact value $F(0)$. Positive
  derivatives through six and the value difference cost
  $C L^{-1} J_++P_Lt A$. Indeed a first response is
  $O(1/L)$ and the integrable noise replacement at order zero
  costs $P_L S_y^{-1}J_+$ by (2), absorbed below $L^{-1}J_+$.
  Changes in framing and higher responses have the small $t$
  factor. The two open ends give another $C L^{-3}$. For
  **opposite** signs an internal Wick contraction can instead
  leave zero slots. Its flat constant contribution goes to
  $U'$, with size at most $C L^{3-8} A$ after rescaling.
  In the active part subtract its value at identity on the same
  ball. The constant drops exactly. For example write the
  coefficient as the constant flat contraction on $F(0)$ plus
  the deviations of $F$, kernel, profile and density. Kernel
  changes from the flat lift in the guarded principal term cost
  $P_L t$ by the termwise local bounds and exponential tails,
  including incoming stationary displacement. Equivalently,
  bound the change by integrating positive kernel derivatives
  on the regular local interpolation. The profile deficit
  and changes of the other factors have the preceding bounds.
  Thus the active remainder contributes only
  $\delta J_++e_s A$ to $V'$. On same signs this contraction
  is absent.
* For one slot retain $DF(0)$ on the linear part of the argument
  or its first response. Constant and curl-free affine inputs
  are killed exactly. The remainder in this first derivative
  of the argument costs $C L^{-3} A$. At orders zero and one
  expand the rest through two arguments on $F$. The quadratic
  term at zero costs $C L^{-4}J_++P_Lt A$ by the gradient
  identity, and the third-order remainder $C L^{-3}J_++P_Lt A$.
  For order two the same estimate comes from replacing $D^2F$
  by its value at zero with third-derivative error. From order
  three use (2) directly with the first responses.
  At positive orders the argument replacement, when needed,
  costs $P_L S_y^{-1}J_++P_L t A$ since the first response
  has no leading noise. Absorb the first term below
  $L^{-3}J_+$. At order zero there can also be
  $P_L S_y^{-1} A$, absorbed below $L^{-3} A$ in the full
  norm **only**. This last error is not put into the
  $g$-size remainder. One open end gives $C L^{-3/2}$.

All estimates involving $S_y^{-1}$ here precede polynomial
losses in $S_y$ from other components. They are used on the
isolated principal term only. Terms outside it have their own
small multiplier. There is no seventh derivative in these
arguments.

## 4. What the outgoing test transmits

For the full value and first-derivative bound on the remaining
leading terms use A/division_linear (2)–(3) on this lift.
Specifically the fine difference of either direct flat end
has outgoing twice-weighted sum $\le C L^{-5/2}$. In the
inverse cell formula Rows (6)–(7) a unit difference inserts
$e^{iq_{l,\mu}}-1$ of size $\le C(1+|l_\mu|)/L$. The fourth
powers of box coefficients still sum on a fixed strip.
Use the continued principal coefficient there. Contour shift
pays the two distance moments uniformly in accumulated width.
The direct ends lie in the appropriate fine bands. Insert
the corresponding flat projections on the tensors on the dual
side before collapsing the slot positions. Their second
moments are uniformly bounded by A/bands §2. This order matters
because the individual open at one position need not itself
test a single chirality.

For $k=1,2$, moving the projected positions to the anchor in
the product of rows costs
$C L^{-3k/2-1}(1+D)^2$, $D$ the old farthest displacement
after projection. For $D\le L$ telescope one row at a time,
with bounded parent shift. For $D>L$ use
$(1+D/L)^2\le C(1+D)^2/L$ separately. The projection moments
pay the increase of $D$. At the common position the slot
tensor is its zero-momentum projected sum, with the same
alternation for the pair. For a singleton the curvature
direction is also common to all its positions. Its linear
part has norm $\le C/L^2$ and the symmetric piece is a
gradient. Thus the leading full cost in (1) is $C P$
plus a $C/L$ full-norm error. These comparisons are numerical
on the common mask. Restoring transports and omitting terms
outside that mask uses the small frame and length errors of
§§2–3, as in A/division_linear 231–259.

For $P'$ itself **omit the collapse entirely**. Test both
outgoing slots on constant signed band tests or the one slot on
that test after the radial derivative at identity. The absolute
convergence in Rows (7) permits summation before taking
moduli. At *each* incoming offset the sum is exactly
$L^{-3/2} P_+$ for a particle or $L^{-3/2} P_-$ for a hole
in its paired coordinates. At zero only the principal alias
survives, with multiplier $\sqrt L$ times the inverse-cell
factor $L^{-2}$. The two-slot value therefore tests exactly
$L^{-3}$ times the incoming reading on the flat full sums.
The single slot has one further derivative. The affine
extension of the coarse radial potential has exactly the fine
curl multiplier $L^{-2}t'/t$. Indeed N (8.18)–(8.19), (13.6)
and the calculation on pp. 1025, 1036 give principal multiplier
$L^{-1}$ times the identity at zero and nonprincipal zeros
of order at least two. Differentiating the fine plane wave
supplies $1/L$ more. The derivative of the principal amplitude
and translation to the assigned root only add constant
potentials. Cutoff changes at the guard margin have
$P_L e^{-c_L b}$ error by the stationary row moments. The
gradient identity kills the constants. The derivative on
an end has no leading term since $F(0)=0$ for one slot.
All of these tests use full ordered slot tensors. No absolute
bound on separate spin components is used to infer cancellation.

Integrate the constant leading contribution against the normalized
marginal before taking absolute values, with the profile deficit
treated separately. Its absolute mass estimate alone would give an
excessive logarithmic loss on the complex band. Consequently the
leading test acts diagonally by $t'/t$ and
$1$ after scaling. At the coarse identity the deterministic
argument vanishes. The two-slot deviation from $F(0)$ and
the one-slot deviation from $DF(0)$ on the actual argument
are bounded by (2) times the integrated
$P_L(t+S_y^{-1})$ error. The $S_y^{-1}$ portion multiplies
$J_+$ and can be made $\le L^{-1}J_+$ even after the fixed
scaling. All errors where a kernel, frame, higher sensitivity
or density is differentiated have a $t$ factor or a tail
rate. Thus the $C/L$ loss on all of $A$ from the position
collapse has **no place in the reading bound**. This proves
(1), including the separate active and fresh estimates. In
particular a local neutral pair is allowed to generate a
constant after a contraction. Feeding its unremoved
constant back into the active map would invalidate (1).
