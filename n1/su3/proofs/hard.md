# Haar derivatives at measured color frames

OpenAI Codex, 2027-01-01. E07–10. We need a polynomial
absolute bound for resolving separate hits in the
[measured jet argument §1](../../research/overlap_adjoint_20261205/MeasuredEquations/jets.md).
In the octet there are both a rectangular polar map
and an oriented normal. Differentiating their bounded
values as if all derivatives were bounded would be
incorrect.

## 1. Local densities in the original normalization

Use the massless microscopic end of [retained §1](retained.md)
at fixed $d,t$. Let $M=a_0/a$, $y=y_N\asymp1+\log M$.
Fix any finite number of bonds and any fixed number
of microscopic slots. With the source order and $X$
of deletions write
\[
       W_I(U)=G_\beta(U)
       \langle\Omega,X_I\Psi_P\rangle/\mathcal Z .
\]
For a fixed set $B$ of bonds and a fixed multi-index
of ordered link derivatives,
\[
   \int dU_{B^c}\,\sup_{U_B}|\partial^\alpha W_I(U)|
                                    \le C_{\alpha,B,d}(1+y)^C .    \tag{1}
\]
The constant uses the count of bonds, uniformly in
their locations. All derivatives in this statement
are on the density, before any nonsmooth test.

Here are details of the collar estimate. Normalize $w$
of finite §1 by $w(1)$. All its fixed derivatives are
bounded in modulus by a constant times the analogous
convolution $v$ of $b^{1/2}$ in place of $b$, with
constant normalization. Indeed each derivative under
the integral produces a fixed polynomial in the
inverse distances to the bump endpoints, absorbed
by half of the original exponents. The support of
$v$ is the same closed support and zeros of $w$
remain zeros. Choose a smooth nonnegative class
cutoff equal to zero near identity and one outside
a slightly larger neighborhood on which $w\ge1/2$.
Use $v_0$ for $v$ times this cutoff. Then all the
derivatives under consideration are dominated by
$C(w+v_0)$. The derivative-free comparison uses
this same positive weight. Wilson derivatives cost
only powers of $1+y$ times the Wilson factor.

To justify this replacement inside the **normalized**
absolute estimate, insert $v_0$ on any fixed subset
of the affected faces in place of $w$, retaining the
same Wilson penalties, other faces and original
denominator. The extra source at each such face
is scalar and nonnegative. It is supported entirely
on the failed side for large $N$. In startup §2
the factor on a marked face in the flag group now
uses $v_0$ with the same extracted constants instead
of the full normalized collar. Its supremum is
bounded by a fixed constant, the failed Wilson price
still has $3r_p^2/8$ left, and no unmarked regular
coefficient, predictor or extraction changes.
For a simultaneous proof use square-zero marks $z_p$
in $w+z_p v_0$ of radius $\exp(3S_y^{3/2})$,
$S_y=\exp((\log\log y)^2)$. At most $24m$ eligible
faces meet $m$ flags, so even the product of these
radii fits the spare $c S_y^2 m$ in startup (2).
Keep the same face predicates, including the collar
support, on each branch. This verification uses only
the norm on the failed factors. If a derivative at
fixed failure predicates is needed, $v_0$ is smooth
with the same support and the fixed-index constants
go into the delay. Every inserted face has a prescribed
anchor. The initial total over covers through that
anchor is at most $e^{-c_j S_y^2}$ after the radii
by the flag walk in startup §2. It therefore satisfies
the distinguished-event estimate of retained §1
with zero length. Explicitly the induction there
uses the total through the fixed mark, with no
child sum, paying $C_j L^{-3}$ after extracting
its scalar and the same small hit for further marks.
Overlapping marked faces in one flag group use the
same anchor estimate with all their radii. Use a
fixed packing constant allowing all these labels at
one parent. This gives the same bounded scalar sum
and terminal bound before removing their radii.
The complete-pair inequalities of variation §1 apply
under each positive modified weight, and the empty
coefficient in the expansion uses the original
vacuum division. Thus the integrated absolute slot
bound is still $C_{d,I}(1+y)^C$, with a gain
$e^{-S_y^{3/2}}$ if a face was prescribed. If the
face has fixed chord bounded below one may instead
reserve $e^{c y}$ at that face, reducing $c$ by
a fixed incidence factor in the Wilson price.

Differentiation of the ket uses the ordered pair
formula of deletions §1. Iterating it produces a fixed
finite sum of occupied coefficients with at most
two additional slots per derivative and products
of marked kernel entries. Summing the new indices
costs a constant per fixed order by the two tails
through the marked bond of deletions §3. Trace terms
use the same bound. All marks on the scalar weight
were covered above. This proves the integrated
absolute bound at any fixed differentiated order.
The density extends smoothly by zero off the collar:
the overlap is smooth in a neighborhood of the
closed support by finite §2 and the scalar bump
and all its derivatives vanish at its outer boundary.
The actual occupied coefficients are smooth there
by their polynomial formula. Use the elementary
compact chart estimate
$\sup |h|\le C\sum_{|\beta|\le8|B|}\|\partial^\beta h\|_1$
on $SU(3)^B$, by integration once in every coordinate
on a compactly cut off chart and a finite partition.
Left invariant directions span with bounded coefficients
on these charts. Applying it before integrating the
other links proves (1). The same argument works with
a fixed number of actual differentiated face factors
left in the weight, keeping each such factor with
its face only once.

## 2. First derivatives of the two frames

Work on the fixed local windows of [moments §1](moments.md).
For the clover choose one leaf in each of the six
planes and its opposite edge parallel to the first
direction. Each chosen edge occurs just once in
the six clovers at this site and affects only
that plane. Indeed its transverse signed offset
identifies the second axis and its direction and
first offset identify the first axis and quadrant.
Use large enough $N$ that no such neighbor is a
periodic image of a different one. For the seven
spatial plaquettes use their seven private edges
as in moments. We need these two choices separately.
Keeping the other links fixed gives independent
Haar variables on these products. On the admissible
arc the map
$U\mapsto \Pi_0(U-U^*)/2$ has a uniformly bounded
inverse Jacobian on its image. In left directions
its differential differs from the identity by at
most $\|U-1\|_{\rm op}$ in Hilbert–Schmidt operator
norm, by orthogonal projection. Injectivity there
also follows in logarithm coordinates: the derivative
of $\Pi_0\sinh A-A$ has norm at most
$\cosh(\|A\|_{\rm op})-1<1/2$ on the convex ball
$\|A\|_{\rm op}<1/40$ containing the logarithms.

Drop the other collar restrictions for this Haar
volume upper bound only. In **unscaled** Lie coordinates
the array of columns of either rectangular matrix
therefore has bounded density in a fixed ball, with
the clover factor $1/4$ and fixed offsets included.
A tube $\sigma_{\min}\le u\le1$ has volume at most
$C u^{9-l}$ for $l=6,7$ columns respectively. In fact
a unit right vector giving the small norm has a
component of size at least $l^{-1/2}$. The corresponding
column is within $\sqrt l\,u$ of the span of the
other $l-1$, of codimension at least $9-l$. Integrate
that column first and sum the choices.

Both frames are homogeneous of degree zero for common
positive rescaling. Their differentials have norm
at most $C/\sigma_{\min}$ in the unscaled coordinates.
For $Y=Q R$ with positive triangular diagonal,
$\dot Y R^{-1}=\dot Q+Q\dot R R^{-1}$. The strictly
lower part after multiplication by $Q^t$ determines
the skew matrix $Q^t\dot Q$, and the perpendicular
part gives $(1-QQ^t)\dot Q$. This proves the bound,
also for the normal by multilinearity. For the
polar factor $Y=QH$, $H>0$, subtract the transpose
of $Q^t\dot Y$ to obtain the equation
$H(Q^t\dot Q)+(Q^t\dot Q)H=Q^t\dot Y-\dot Y^t Q$.
Diagonalize $H$ and use the same perpendicular
calculation. The tube powers are both greater than
one, so these first derivatives are integrable.
There is no distribution on the deficient set:
cut away $\sigma_{\min}<u$ by a Lipschitz transition
of width $u$, and the derivative of the cutoff costs
$O(u^{8-l})$ in the integral. Use ordinary smoothing
of this cutoff or the weak derivative rule in charts.

## 3. Use in a contact

For a fixed number of mutually separated varied
gauge roots there is at most one derivative per
root. At that root differentiate any one smooth
path occurrence or any one local frame placement,
keeping the remaining local factors bounded by
their value bounds. The same per-root estimate
holds for a derivative of a pair of such factors
by the product rule. Use (1) with $B$ the union of
the fixed windows of the differentiated frames.
Their windows are disjoint at distinct roots for
all sufficiently small spacings. Thus the tube
integrals multiply, and the integrated absolute
bounds remain polynomial. Multiple occurrences
inside a single window require only the sum of
first derivatives. If the derivative is on a
joint hard graph test, move it weakly onto the
other factors. It then differentiates at most
one local frame in that new term at that root.
This yields finite measures even against arbitrary
bounded Borel multipliers. Use one weak derivative
of the **whole** such multiplier. Smooth functions
of separately specified paths may have individual
occurrence derivatives with their own smooth
bounds. This argument does not multiply two
distributional derivatives of a discontinuous
function.
