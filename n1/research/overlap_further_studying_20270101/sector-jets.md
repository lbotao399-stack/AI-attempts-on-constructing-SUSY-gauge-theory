# One subtraction on every finite list from separate sector thresholds

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We treat the common-threshold
dependency in [the contact audit §§2–5](../actual_E15_E16_threshold_dependency_audit_20261231/README.md).
The point is to solve for **local counterterms**. We do not
assert differentiability of the mean connected coefficient.

Use the selected massless AP theory and the pre-threshold
operator, distribution, sector and local contact hypotheses of
[Connected](../overlap_adjoint_20261205/overlap_gap_ward_connected_dec27.md).
Use the algebraic steps of
[Null directions §§1–3](../overlap_adjoint_20261205/overlap_gap_ward_null_dec27.md)
and [Lift §1](../overlap_adjoint_20261205/overlap_gap_ward_lift_dec27.md)
before their numerical Taylor subtraction. Specifically these
steps need the actual convergent free null projections, centered
local identities, inverse triangular changes, inversion and
charge, and the homogeneous field outputs. For the degree
calculation use [Subtraction §1](../overlap_adjoint_20261205/overlap_gap_ward_subtraction_dec27.md)
only. None of these steps takes a Fourier moment at infinity.
Use one normalized sector functional $Z_\lambda$ at a time,
including all local products, as in
[Sector identities](../overlap_adjoint_20261205/overlap_diagonal_density_charges_dec26.md).
All hypotheses on the physical trajectory prior to the
threshold step remain.

**Result.** For the existence of a common local change giving
Lift (5), it suffices that for almost every sector $\lambda$
\[
          1_{[0,d_\lambda]}(H_\lambda)
                 =|\Omega_\lambda\rangle\langle\Omega_\lambda|,
                \qquad d_\lambda>0 .                                 \tag{1}
\]
There is no lower bound on the essential infimum in this
argument, and no integrability requirement on $1/d_\lambda$.
A weaker condition without thresholds is given in §4. The
new numbers can differ from those in Lift (3) when the latter
Taylor prescription is undefined. In the setting of the
common threshold the prescription of §3 below can be chosen
to return exactly the original numbers.

## 1. Linear equations before averaging

In the coordinates $v[j]$ of Null directions let $Z^\circ$
be the collapsed product with all selected null coordinates
removed, still **before** numerical subtraction. On a list
$I$ put
\[
         w'_I=4+\sum_{i\in I}(\Delta_i+2j_i-4).
\]
Use the two supercurrent families and the translation rows
together. Write $D=\partial_\xi-\partial_{X^\circ}$ for any
of these rows and $b=b^\circ$ for its numerical term. Here
$\xi$ in $D$ denotes the insertion, unrelated to the scalar
chiral square. For every good sector,
\[
         D Z^\circ_\lambda=b Z^\circ_\lambda,\qquad
         D W_\lambda=b,\qquad W_\lambda=\log Z^\circ_\lambda .
                                                                    \tag{2}
\]
These are the compact-test identities in Connected (4)
**before** the integration there. The empty coefficient is
one. The chain rule counts all ordered differentiated
contacts, also with independent field equation sources.
In particular $D$ and $b$ do not depend on $\lambda$.
A singleton of $W_\lambda$ can have a nonzero mean
$m_{\lambda,v}$. It is integrable with average zero by
the original centering. The same value occurs for every
$j$ on the same base direction. A declared derivative
has zero mean.

By (1), the proof of Connected (1) in one sector applies
using $d_\lambda$ in the heat estimate. In detail, split
a finite translated list at its largest coordinate gap,
at least the diameter divided by $2(|I|-1)$. At a large
gap group the words on each side into positive slabs with
the fixed margins of the sector products. Replacing the
intervening heat operator by the vacuum projection costs
$C_{I,\lambda}\exp(-d_\lambda R/(2(|I|-1)))$ in fixed
cube seminorms, allowing the bounded loss of width inside
the constant. This holds on every sublist crossing the gap.
After replacement the moment series factors and the mixed
coefficient of its log is zero. Telescoping gives the same
decay for the connected coefficient. At bounded $R$ use
the compact-test bound. Fourier series on enlarged cubes
give the estimate on joint tests at finite derivative
cost. In particular all relative moments exist in this
sector, also when some slots coincide. This argument needs
only the sector slab and rotation statements used in
Connected §1.

Take Taylor polynomials on the momentum conservation plane
as in Connected §2, defining
\[
       u_{\lambda,I}=[W_\lambda(I)]_{\le w'_I}.
\]
A negative bound gives zero. Retain all singleton values
for now. For a divergence on spectators $I$ set $h=w'_I+s$,
$s=1/2$ or $1$. For allowed numerical parity $h$ is integral.
The divergence term carries $k=1+l$ powers of momenta
including internal derivatives of its representative. Its
coefficient has budget $h-k$. Every field output on any
incident set has the **same** budget rule by Lift (1),(4).
The map on conserved momenta is linear, replacing the
incident momenta by their sum. Thus projection through $h$
in (2) gives
\[
                             D u_\lambda=b .                         \tag{3}
\]
If $h<0$ no numerical term is allowed and every input
coefficient on this row is zero after truncation. The case
of the empty list follows from translation invariance of a
singleton on a differentiated profile.

## 2. Integrate only a finite-dimensional obstruction

Write the unknown of the desired subtraction as $u$ with
singleton entries **fixed to zero**. In real and imaginary
coordinates, (3) for the other entries has the form
\[
                       A u_\lambda^{\ge2}=b-B m_\lambda .             \tag{4}
\]
Each row has finite support. The only numerical functions
of the sector on the right are singleton means. Include
permutation and linearity conditions in the equations.
Do not require the original charge or reflection to fix
an individual sector.

For a finite combination $y$ of rows with $yA=0$,
\[
                         y b=y B m_\lambda
\]
almost everywhere by (4). Both sides are integrable, and
integration gives $yb=0$. This proves exactly the
left-null test of the audit, **for every finite subsystem**.
There is no passage of a Taylor limit through a sector
integral. Nor is the value of a high derivative at small
$d_\lambda$ bounded in this step.

For completeness let $E$ be the real vector space of
finite rows in the unknown coordinates. Assign the value
$b_r$ to row $A_r$. The preceding argument proves that
this defines a linear functional on their span. Extend it
to $E$ by linear algebra. Its values on the coordinate
vectors define a simultaneous solution on every list.
One explicit rule for countably many rows is to enumerate
them, reduce each new finite row against previous pivots
choosing the **largest** remaining column as pivot, and
store it without changing earlier pivots. A zero row
requires zero reduced right side as just proved. In the
union solve the stored equations in increasing pivot
index with all free values zero. Each equation has only
strictly smaller secondary indices. Determining that a
particular index never becomes a pivot can require the
full union. This argument proves existence and finite
consistency, not a uniform finite stopping criterion.

Average the solution under the finite signed rotations,
charge and antilinear reflection acting on the **equations
and unknowns together**. This preserves (3) with zero
singletons by equivariance of the operator system. If
a compact rotation action on the actual columns and
equations is used, average on each finite representation.
The product $e^{-u} Z^\circ$ has zero numerical Ward terms
beside every exterior since $Du=b$ on the local coefficients.
It obeys the support, degree, inverse change and commutator
statements of Lift §§2–3 by their polynomial proofs. In
particular the mixed bracket keeps the coefficient measured
on the single supercurrents. The product is common across
the sectors even if almost every sector breaks a discrete
symmetry. The construction uses only the independent
columns already present. It does not change the physical
measure or discard coincident terms of the equations.

## 3. An extension that retains the null contact formula

There is also a convenient way to make the choice with
the consistency under changes of $j$ of Lift (7). Each
individual Taylor coefficient is a measurable finite-valued
function of $\lambda$ modulo almost-everywhere equality.
Indeed take increasing finite sums over relative cubes
with smooth cutoffs as in Connected §2, using measurable
compact sector tests. Take real and imaginary parts. On
the real span of these functions and the integrable
functions, extend the integral linearly from the latter.
Call one such extension $L$. Use the same $L$ throughout,
extending it by complex linearity. It preserves conjugation.
This is only an algebraic choice of finite constants. It
is neither a positive expectation on unbounded functions
nor a prescription for assigning infinite spectral moments
in an individual sector.

Take $u_I=L(u_{\lambda,I})$ coefficientwise, then apply
the symmetry average above. Equation (3) and the singleton
condition follow since every row is finite, constants are
fixed and $L(m_{\lambda,v})=0$. The coefficients for every
choice of indices on a common base list are the truncations
of a **single formal series**, irrespective of whether
that series converges. Thus the contact on
$n_j(v)=v[j]-v[0]$ is exactly the negative difference of
the two truncations, as in Lift (7). No solution of an
infinite linear system with prescribed nonzero transverse
parts on a smaller list is needed. If the original
dominated Taylor differentiation is available, $L$ agrees
with it on every coefficient. The symmetry average then
leaves those numbers unchanged.

## 4. Weaker sufficient tests

The two places using (1) admit the following weakenings.

* For any finite set of rows, it suffices to have a set of
  sectors on which the polynomial equations (3) hold before
  removing singleton means and whose vectors of the finitely
  many required singleton means contain zero in their **affine
  span** over the reals. Indeed a finite affine combination
  then solves (4) with right side $b$. Equivalently each
  functional constant on those mean vectors takes that same
  value at zero. The set may depend on the finite rows.
  Include any required null band equalities as finite rows
  in this use of §2.
* A sufficient sector regularity for these tests is a
  distributional expansion at the origin. For each coefficient
  used with budget $k$, on the reduced momentum plane require
  \[
      W_\lambda(I;\tau\,\cdot)=
         \sum_{0\le a\le k}\tau^a P_{\lambda,I,a}
                           + o_{\mathcal D'}(\tau^k)
                  \quad(\tau\downarrow0),
  \]
  with homogeneous **polynomials** of degrees $a$. Use an
  empty sum for $k<0$. Only the largest required budget on
  a common base list is needed. Reduced momenta of a merged
  list are obtained by a surjective linear map, as any
  total can be allocated among its preimages. Pullback is
  continuous on distributions in this case, by integrating
  the compact test along the kernel in linear coordinates.
  It commutes with simultaneous dilation. Thus in (2) each
  multiplier of degree $l$ costs exactly $\tau^l$ and the
  expansion through $h-l$ suffices. Testing and comparing
  powers through $h$ proves (3). This argument excludes the
  spurious use of a Taylor rule on $1/|p|^2$.

In particular [the sector theorem](../mass_gap_20261227/gap_sector_dec27.md)
with its own hypotheses and nonzero square supplies (1)
directly, with no use of the subsequent common threshold
theorem. The resulting local subtraction does not prove
that the mean of the connected functions is smooth, that
the sector hypotheses are satisfied on the selected
trajectory, or that the square is nonzero. [The two-point
argument](two-point-ward.md) bypasses even (1) in its
stated range.
