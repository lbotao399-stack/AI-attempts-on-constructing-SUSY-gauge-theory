# Uniform estimate after subtraction

All dependencies and ranges are those of [README](README.md).
Write $A_s=(E_s^A,K_s^A)$ for the actual unmarked A arrays after
reset at this resolution. Use the **same** numerical data for the
twisted arrays, called $B_s$. This does not mean their regular
coefficients satisfy a short-zero condition. Use the maximum of
the regular anchored and exceptional hit norms. The letter weight
is $h$ in A, unrelated to the flux parity. Use $M=n_{b_s}(X)$
as in N p. 44. In this file a subscript on a norm denotes the
exponent of $M$, with the scale specified by the arrays.

## 1. The transport and where a reserve is needed

Set $\tau_s$ of a labelled A array to zero on supports of periodic
maximum diameter at least $n_s/16$. On each other support lift about
its anchor and pull back all link arguments, transport all slots and
use the assigned frame rule of [repair](repair.md). Use the complete
stored geometric support when testing size. Count a final external
flag test by its stored center as in N p. 44, not by its extra
one-plaquette margin. The fixed one-plaquette neighborhoods
of final flag consults may be included in the lift with their bounded
margin without changing the A overlap rule. They enter in full when
integrated. The sign for a spin endpoint is that of the two
corresponding trivializations, so the four common AP signs cancel
in the change from A. An arbitrary relifting is a common gauge
rotation, with an even number of spin signs. Nearby residues lift
uniquely in this prescription. It is a contraction at the same
exponent because periodic distances, the whole-direction norms,
assigned sets and all tests agree, the slot changes are diagonal
signs and Haar arguments use the same joint substitutions.

When tracing histories include each read region, negative query,
path even after a coordinate deletion, every transmitted incidence
and the entire old support projected to parent cells. A raw output
of diameter $<n_s/32$ then has each old support of diameter
$\le L(n_s/32+2)<Ln_s/16$. All the lifts agree up to translations.
Each query in the integration is on that same chart. This applies
also to a connected chain of arbitrarily many short choices if the
whole chain fits, including the tag law on **this same torus**.
Hence the two computations on common inputs agree there. The
finite Gaussian cut is essential. By [generated](generated.md) it
has exact matching local covariances and marginal densities,
including holes with matching geometry. Full inverse errors
are expanded as chains with all their dependencies, never replaced
by a purported finite-range full inverse.

The diameter test is applied to the labelled functions **after**
the specified local cancellations but **before** any further
forgetting of support. The following is the useful quantitative
form. At the common input $\tau_{s+1}A_{s+1}$:

* One can use the same local representation for both charts on
  the short output. Contributions requiring a record of diameter
  $\ge n_s/32$ in either calculation, including projections of
  omitted inputs and complete winding paths, have a combined
  bound $C_{L,h} w_s$ in the norm with exponent $4$.
  The proof below uses any fixed larger exponents needed in
  intermediate sums. An identical estimate holds for startup.
* A per-root free or stationary image constant carried separately
  can instead cost $C_L(1+x_s)^C e^{-c_L n_s}$. It must be retained
  once. An unrecorded interaction cannot be treated as a free
  image constant. With the convention in §2 below one need not
  carry a separate free term.

Only the rough $C_{L,h}$, independent of $s,i,N,x$, is needed
on the tails. No factor $p$ or $x_s^\nu$ is allowed in front of
$w_s$ there. In particular a raw $pg$ hit at an extra cover
exponent is insufficient when $n_s/b_s$ stays fixed.

## 2. The common-input expansion

Apply [charts](charts.md) with enough reserve for exponent $4$
even after the fixed number of exclusions and changes of masks.
At startup (2) of A directly gives $o(w_s)$ at this exponent
on increasing the delay. The short Wilson conversion uses the
same lifted tensors, hence even its translated cancellations
are made identically on B. A long changed repair choice at
startup was charged before the compulsory product was summed.

Here is a convenient exact treatment of the two extensive free
subtractions in a step.

1. In N (11.3) use the *A* no-hole flat cut determinant, with
   the same tree choices. In (11.4) add back precisely the same
   flat logarithm. This is an algebraic identity for any positive
   reference determinant. Its independence of the tree on A and
   the bounded-window estimates on either lattice are in
   generated.md. The flat diagonal subtractions at the window
   are thus the same local numbers in corresponding frames.
   Retain the A ordered chain expansion for its remaining terms,
   with A scalar values and the original support and tests.
   This choice is independent of the B sector and costs the
   original N (10.24)–(10.27) bound. No corresponding seam change
   is made to the **actual** cut inverse.
2. For the occupied scalar subtract individually the A flat
   values of the trace expansions at the same wave, keeping
   the paths as in components 206–253 and wave 135–163. This
   sums to the A logarithm. A flat scalar on a short trace has
   the same value. If the closed spin or adjoint character
   differs, the trace path has length $\ge n_s$ in coarse units.
   If a full-period curvature enters $I,G$ its radius is at
   least the corresponding side. All these terms have summable
   **length** with a rate to spare by charts §1. They may be
   bounded at the long-length price even if they are constants.
   For an open term use instead the cover free matrix with its
   *actual* endpoint transport, at fixed lifted displacement.
   At zero wave the complete undressed graph vanishes in the
   free continuous symbol, so these open subtractions sum to
   zero on the cover before descent. Curvature insertions with
   full-period slots stay long regardless of their value on
   the flat twisted field. At linear order in the wave the
   corresponding cover sum gives the stencil in wave (3).
   No translated open identity on one finite mesh is required.

Thus the differences of reference pressures computed in generated.md
are optional diagnostics. Adding them on top of this convention
would count a difference twice. Nonlocal numerical contractions in
the A fit are common fixed data.

At zero wave grade the positive sums of charts §4 as in components
562–607. For no incoming $E$ inflate grade $j$ by $|\zeta|^j$,
using one factor $|\zeta|^3$ for a component containing a seed,
event, long occupied term or the N (14.1) exceptions. On
$|\zeta|\le c g^{-1}[C_{L,h}(1+b+S_y)]^{-J}$, $J$ fixed sufficiently
large for both trees, each graded short insertion still fits
their smallness condition. The exceptions have exponential gains
in $b$ or $S_y^2$ before summation. Thus all grades beyond two
cost $pg^3$ by Cauchy on each label. This step uses the common
integrated majorant **with** the reserve. The two surviving
coefficients are the signed integrated singletons and covariances
in components (4), independent of $K$. They have only bounded
$C_L b$ hulls after disjoint pairs cancel. A disjoint covariance
vanishes in the joint marginal, not necessarily at fixed variables.
The term at a repeated label has its exponential divisor.
[Generated](generated.md) carries out the gauge and mixed
cancellations on these identical local germs, including the
A stationary use of its signed symmetry, with bound $o(w_s/L)$.
There is no uncancelled winding sum of these two grades.
Absolute estimates on signed changes of indicators here are used
with the compulsory flag price in §3.

With $E$ present inflate the $E$ majorants by $\epsilon_*/\eta_E$
and the other small weights by $\epsilon_*/g$ with the same kind
of inverse polynomial $\epsilon_*$. A nonprincipal regular term
has either two such occurrences or one and another small weight,
including the ineligible or companion case. Undoing the multipliers
gives $p g\eta_E$ since $\eta_E\le16w_s\ll g$. For $\eta_E=0$
there is no term. This comparison and $pg^3$ both give $o(w_s)$
uniformly since $g^a p\to0$ for all fixed $a>0$.

The principal singleton is the signed integral of inherited (2).
No short-zero hypothesis is needed for the **rough** estimate
$$
 \|\mathrm{principal}(E)\|_4\le(C_4 L^4+o(1))\|E\|_1.                \tag{8}
$$
Keep the original anchor and project to its parent. For each input
cover $k$ and degree $d$ use inherited (3), with a fixed increase
of exponent for the marginal loss,
$$
       C_a e^{Ca k/L}(C_a L^{-3/2})^d
$$
relative to the old weighted slots. The two contracted slot case
has $L^{-5}$ instead. Open ends use the farthest-slot inequality
of inherited 113–128 and the two moments in charts §1. The marginal
loss is $e^{o(1)M}$ by charts §3. A leading first sensitivity in
the old direction unit is bounded by $C$ from (10.30), including
for a far site of a winding input by the *periodic* triangle
inequality. The input differential is taken once on whole
directions. A higher sensitivity, differentiated kernel or density
derivative has an extra $t$ times a polynomial and at most six
lost slot gains. The old exponent, remaining length rate and slot
gains absorb all powers except $C_{L,h}(1+b)^C$ here. These terms
therefore cost $o(1)\|E\|_1$. There are at most $L^4$ original
anchors per parent. This proves (8) even for changed coefficients.

On the common part perform the actual finer cancellations of
inherited §§3–4. Inputs with $k<m_L=\lceil L^{1/3}\rceil$ are
retained, together with **all** their translates, by the side
condition. Their affine zeros and the two-leg moment equations
are exactly those on the A lift. For $D\le c_L b$ all tests of
a short singleton, original and enlarged, and both output slots
fit in the same $C_L b$ hull. The same axial path replacements,
root changes and signed differences of indicators hold there.
In particular the completion at displacement $Y$ in inherited
342–449 adds the complete numerical sum and subtracts the omitted
tail on the **same** short indicator with the **same** transporter.
It is an identity of numbers on the cover, with color intertwining
from A. A winding walk added to this numerical completion is also
subtracted. It is not a lost integral over long field arguments.
All other terms in the alignment keep their actual paths and
masks. For the long inputs and long kernel terms one can use (8)
directly on the labelled integrals, before alignment. We require
no short-zero gain on this part. This leaves the small A
representation exactly unchanged on the compared hulls.

At the A fitted wave $z$ take out the additive $z{\cal D}$ with
the open cover prescription above, first on raw links and then
with its positive correction for missing predicates in the forced
gas. Its derivative and position bounds have exponential length
and cost $C_a h^2 |z|$. At each short linear summand subtract its
flat value with this same displacement. The first argument variation
on the guard and all six normalized derivatives have at least
one weak factor, giving $pg|z|$. The higher orders cost $p|z|^2$
on the fixed additive analytic disk before expanding, hence also
$pg|z|$ on $|z|\le g$. Long terms cost $C_{L,h}e^{-c_L b}|z|$.
At a compulsory product differentiate the bounded exponential
in the wave on the segment, using a small part of its rate for
the extra kernels. A separate wave on the Wick decorations is
analytic on a small disk at fixed $L$ by charts §1. Their
nonconstant occurrences require incoming factors or seeds and
sum to $pg$ on that disk, so the difference costs $pg|z|$.
The marked occurrence in this calculation is just a variation
in the auxiliary wave. Increasing its positive weight as in
wave 225–238 before both trees gives the second estimate of
wave (5) on the whole input domain. Since A fixes
$h^2|z|\le C w_s/L$, both the stencil and the remainder fit
$O_{L,h}(w_s)$ with the spare cover weight.

## 3. Keeping the fitted A data

After the two cumulants, inherited alignments and wave insertion,
use the actual A reset in the following order.

* For $Z=J_{<}(E'(z))$ **from A**, use wave 274–321. Insert
  $Z$ times its nearest-neighbor two-leg stencil on the short
  support and the negative on the enlarged support of cover
  exactly $m_L$. The enlargement is bounded by $(2b+1)m_L$
  in diameter. Use the two good indicators and put the negative
  of their masked sum into the exceptional exponential.
  This is exactly zero in the combined exponent. The total norm
  cost at the required exponent $a$ is
  $C_a h^2 e^{a m_L}|Z|\le C'_{L,h} w_s$.
* For short scalars with A value $c_i$ and indicator $\chi_i$,
  use the exact identity
  $$
      \chi_i f_i=c_i+\chi_i(f_i-c_i)-(1-\chi_i)c_i.
  $$
  Transport its A Hessian subtraction
  $\tfrac12 B_i({\cal C}(o_i),{\cal C}(o_i))$ with the clover
  of reset §2. Keep all union-indicator differences. The affine
  test and the alignment of the clovers are performed on A.
  The transported short scalar has the same value and Hessian
  on its lift. With one anchor per site, the sum of the aligned
  removed terms carries $+d_{\rm loc}/2$ on the masked clover
  square. Include **all** cover responses at zero momentum in
  allocating this sum to direct and squared atoms, also winding
  atoms. This is a numerical identity of response tensors on the
  cover. It never tests a globally constant color field on B.
  Give each contribution the full atom path, clover and selector
  support, including the indicator changes. For its sum with
  $-d_{\rm loc}S_{\rm cl}$ the actual clipped price and both
  masked classical corrections remain in force.
* For $+d_q S_{\rm cl}$ with $d_q=-G_q(E_1^A)/\kappa_q$ use
  reset 237–278, moving each short atom onto the prescribed
  support of cover $m_L$ and keeping the signed indicator
  discrepancies and clipping terms. This and the preceding
  adjustment cost at most
  $C_{L,h}(t')^2 (|d_q|+|d_{\rm loc}|)=O_{L,h}(w_s)$
  on the regular domain, including the fixed enlargement
  factors. Indeed at exponent $a$ the prescribed short extension
  costs at most $e^{a m_L}$ and the coefficient estimate is
  reset (6). The long placements obey the same estimate by
  the exponential path sums, including the two clover stencils.
  A selector on a good branch is fixed, and the absolute
  unscaled discrepancy at a flag may instead use
  $C_{L,h}(1+b)^C(|d_{\rm loc}|+|d_q|)=o(1)$, with arbitrarily
  many additional **fixed** powers of $b$.

At each change from $X$ to $Y\supseteq X$ retain
$(\chi_X-\chi_Y)F$ in the additional exponential on its old good
domain. Use the union for two nonnested tests. The complete enlarged
hit of the attachment times fixed powers of $1+b$ tends to zero
by the respective bounds of generated, inherited, wave and reset.
Each nonzero occurrence meets a flag. Restore exclusions and merge
with the entire forced supports, preserving the positive and
negative assignments as in components 534–560. One must draw the
flag gain from the compulsory product **before** the summation.
In particular no $pg$ cost of an attachment is asserted to be
$O(w_s)$ on its own. With a tilt as in charts §4 the final forced
hit, including new components, is at most $C_L e^{-c_L S_y^2}$
even with the spare output exponent. One may restrict by support
size after this operation.

To specify the same construction even when the input is changed,
work with a common-input log and its **difference** at fixed labels.
Apply the preceding local representations and the fixed insertions to
the common log only. Add the difference unchanged in its rough
representation. This is exact addition in the even exponent.
For example if a short $f$ is changed by $r$, keep $\chi r$
unchanged next to the displayed decomposition of $\chi f$.
No zero jet is required of $r$. For the exceptional series perform
the insertions by multiplication and the disjoint merging rule on
the *actual* gas. No logarithm or quotient of a forced gas is used.
Signed exceptional adjustments determined by the common calculation
stay fixed in this comparison. Dynamic changes of predicates used
to obtain the raw gas are already included in the fixed lists of
charts §3. Consequently the combined choice is analytic in the
input lines for the estimates below.

All projected short A inputs involved in reorganizing terms have
their ordinary hulls below $n_s/32$ by the fixed side margin.
The only numerical use of nonlocal data in the short additions is
through the common A constants, coefficients or identical cover
completions. In particular do not shrink a long tested support
merely because a letter disappeared, a path has opposite endpoints
on the same physical site, or a value became constant. The alignment
and removal of tests that really change a support took place on
the common local hulls with the explicit attachments above.
A pre-existing long atom in a response allocation keeps its length
payment. Every enlarged, merged or unaligned tested contribution still
has the increased exponent at the stage where its diameter is used.
This proves the common-input estimate in §1, including both cases
where a projected old entry is dropped and where only the output
fails the transport cutoff.

In particular the output coefficient on both lattices is precisely
$$
   \beta'=\beta+u_{g,s}+u_{f,s}-d_{\rm loc}+d_q ,
$$
with $S_{\rm cl}$ having positive action sign. In the residual
exponent the extra matter term is $+u_{f,s}S_{\rm cl}$ and the
last two signs are $-d_{\rm loc},+d_q$. The extracted scalar
on both is precisely A/reset (7),
$$
 u_s-u_{s+1}=
 -4 n_s^4\log Z_{\beta\alpha}
 +(3L^4+1)n_s^4\log[(2\pi/\beta)^{3/2}j(0)]
 -\tfrac12\log\det M_A+\log\lambda^A_z(1,1)+\sum_i c_i .
$$
$M_A$ is the *flat cut* precision with inactive identity completion.
The noise stiffness here is $\alpha$ and $j(0)$ is the probability
Haar Jacobian. Keep the separate physical bare constant from startup
(1). The original coupling, displacement, wave and
$W^\chi_{q_f},G_{q_g}$ choices and therefore the fitted trajectory have not been changed
on A. Specifically use the four-AP reading at
$\pm q_f(1,1,1,1)$ of A/overlap_antiperiodic_hierarchy_dec25.md
37–43, 113–126, and the unchanged gauge test at $q_g e_0$.
The identities impose no reading on B.

## 4. Changed inputs, diameter and scale recursion

Take the zero-padded union of labels including every retained
predicate. A common central sign of the frames on one group has no effect on the generated
labels, as in repair.md. For a unit direction along a segment of
small inputs use a disk of radius $w_s$ staying in the $16w_s$
domain. At wave zero the principal Lipschitz bound is (8).
The other regular terms with $E$ cost $pg w_s$ on this disk.
At $E=0$ the two low cumulants are independent of $K$, and the
rest costs $pg^3$. The fixed free and $z{\cal D}$ terms are
independent of both. The remaining wave terms cost $pg|z|$.
For forced components the bound after the fixed changes is
$C_L e^{-c_L S_y^2}$. Cauchy applied before summing majorants
therefore gives an additional Lipschitz cost at most
$$
 C_{L,h}\left(pg+\frac{pg^3+pg|z|+e^{-c_L S_y^2}}{w_s}\right)=o(1).
$$
Choose a fixed $K_L\ge1$ covering this and (8) after all
redistributions. Smallness of an exceptional input per assigned
site was never assumed.

Put $m_s=\lfloor n_s/(96 b_s)\rfloor$. A complete record of
diameter at least $n_s/32$ has $M\ge m_s$ by projecting a connected
ball cover to a witnessing coordinate. This works even for
disconnected endpoint supports. For a winding path use its projected
walk on the torus, keeping every interior step. See [mapping](mapping.md).
At $M\ge m_s$,
$e^M\le 2^{-2m_s} e^{4M}$. In §1 every unpaired contribution
is therefore bounded after summation by $C_{L,h}w_s 2^{-2m_s}$
at exponent one. This includes a long component retained on one
side but discarded in the other pullback. Any separate pure image
error fits too, since
$\log x_s\le\sqrt{b_s}$, $n_s\ge C_L b_s$, and
$-\log w_s=O(\log x_s)$. The stronger tilt bound in repair.md is
consistent with this accounting.

Set $\epsilon_s=\|B_s-\tau_s A_s\|_1$. Starting at the bare end,
the preceding argument gives
$$
 \epsilon_N\le C_* w_N 2^{-2m_N},\qquad
 \epsilon_s\le K_L\epsilon_{s+1}+C_* w_s 2^{-2m_s}.               \tag{9}
$$
Here $C_*$ is fixed before the final side margin. The second
inequality needs the small input condition only when used.
For large delay $w_{s+1}\le w_s$, $b_{s+1}\le 2b_s$ and
$m_{s+1}\ge2m_s$ since $L\ge4$. Take the reference side so
$2K_L\le2^{2m_0}$ and $2C_*2^{-2m_0}\le1/1000$ already
at physical side one. Induction in (9) gives
$$
       \epsilon_s\le 2 C_* w_s 2^{-2m_s}
             \le C' w_s e^{-(\log 2)n_s/(48 b_s)}.                 \tag{10}
$$
Together with the A bound $w_s/1000$ this yields $w_s/500$,
so every disk required on the segment fits and the construction
closes. No factor grows with the starting depth. One may also
use a smaller fixed spare exponent with the blocked comparison
in mapping.md. The rate in (10) is a convenient choice for these
particular diameter margins, without any claim of optimality.

## 5. Absolute and weak first-box estimates

At each resolution use the direct price bounded by two, the
actual selected and masked rows with the path bounds of N
(7.4), Theorems 8.1 and 9.1, and charts §1 for the stationary
scalar and graph. Their per-root absolute sums are bounded at
fixed $L,h$ (multiply the classical rows by $O(x_s)$).
The reference wedge has norm one. Each projected unit slot has
norm at most one. The exterior displacement is
$\exp(d\Gamma(C_s))$ since $C_s^2=0$, and the summed regular log
and the disjoint gas are bounded as in A/division_small 64–98
using (10). The exact empty substitution and the compensation
above give
$$
 \|e^{-u_s}{\cal H}_s^B\|_\infty\le
       \exp[C_{L,h}(1+x_s)n_s^4]
$$
with the usual holomorphic family and the same integral at each
level before compensation. At real data the scalar marginal after
tags is nonnegative by the original undivided Pfaffian and the
normalized likelihoods. Individual signed attachments need no
positivity.

On a first box $0\le i<\log_3 L$, $n=n_0 d=O_L(b_0)$, take
all independent **cover** links within chord $1/x$ of identity.
Each color mesh has at least one AP direction, so $|p|\ge\pi/n$.
By bands (2)–(5) the smallest singular value for projection onto
plus from the reference range at flat links is $\ge c/n$.
The plus graph $X$ has both site squared norms bounded, since
$n^{-4}\sum |p|^{-2}\le C$ on each shifted mesh by dyadic
shells. Summable path perturbations change the projection by
$C_L/x$ in operator norm on this neighborhood. Transporting the
flat range gives the same lower singular bound with $c/2$ and
$\|X(U)-X(1)\|\le C_L n^2/x$, as in division_small (3). The
paired orientation gives overlap at least $(c/(2n))^{6n^4}$.
After conjugation by $\bigwedge(1+X)$ use the two **site** bounds
and the absolute projector column sums, not a factor $n$ per
slot. All flags are absent. Every stationary graph term either
has a small plaquette or a full-period radius, hence its absolute
entry sum is at most $C_L n^4(x^{-1}+e^{-c_L n})$. Therefore the
relative error in division_small (4) is bounded here by
$$
 \exp\{n^4[w_0/500+C_{L,h}(x^{-1}+e^{-c_L n})]\}-1\le1/2
$$
after delay. This includes the possible nonzero flat stationary
displacement. The argument is confined to these first boxes.
It does not use or provide an interacting lower bound on all
periods at a specified fitted target.
