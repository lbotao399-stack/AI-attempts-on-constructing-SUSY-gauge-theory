# R181: the fixed-roster Gaussian coefficient is summable across the two source roots

D06 Issue #300 / evidence PR #303, original Wilson–Majorana,
operator Renko6626, native ChatGPT Astra. Parent
`73eeae02fb883e7bc3d1a98854b5335dbcbc1b81`, main
`f05edd12652ce05f09b14cd6e60ed7b399e4714e`.
This concerns the precise Gaussian coefficient in (2) of
[the first-moment result](first_moment_signed_ibp181.md).
It is not summability of the original signed remainder.

## 1. Actual periodic Gaussian curl kernel

The comparator is the very face/color covariance of #528,
on the periodic gauge torus of side N, with independent colors,
not a separately chosen Gaussian law. Let d_1 denote the ordinary
forward periodic exterior difference on real one-forms, and P
the orthogonal projector to its curl range. In Fourier variables
p, write `δ_j(p)=exp(ip_j)−1`. For p≠0 its symbol on two-forms
is `d_1(p) d_1(p)*/Σ|δ_j|²`, and it is zero at p=0. Indeed
d_1 is exterior multiplication by δ, and on one-forms
`d_1* d_1=|δ|² I−δδ*`, so the displayed operator projects
onto its image at nonzero p. In particular columns and
staggered orientations introduce at most bounded shifts.

For shortest graph distance r between anchored faces,
the same-position and distinct-position covariance obey
```
 |P_(f,g)| ≤ C (1+r)^(-4)                         (1)
```
uniform in N. For completeness, on each dyadic momentum
shell |p|~λ≤1 the displayed symbol has derivatives of order
k bounded by C_k λ^-k, while the smooth outer part
obeys the same statement with λ~1. Use smooth dyadic
cutoffs with comparable support; include one lowest
piece |p|≤C/N. For λ≥c/N, the number of lattice momenta
in a shell and in its shifts by a fixed number of mesh
steps is at most C_k(λ N)^4. The k-th finite difference
in that grid has bound C_k (Nλ)^-k on the supported smooth
shell; a shift of a low shell near the zero cell can
instead be included in the lowest piece with C depending
only on k. Apply discrete summation by parts in a coordinate
with shortest coordinate displacement at least r/4. The
corresponding factor `|e^(2πi r_i/N)−1|` is bounded from
below by a constant times `|r_i|/N`. Thus the normalized
shell Fourier coefficient is bounded by
`C_k λ^4 min(1,(λr)^-k)`. For the lowest piece the normalized
bound is C_k N^-4 by the projector norm, treating p=0
at its actual value zero. Summing the dyadic shells with
k>4 gives (1), with no time seam in this gauge covariance.
The fermionic signs in #528 do not change it.

## 2. Three genuinely cross-patch edges in the cubic cumulant

Let the root link be at e and two fixed scalar reader
patches centered at x,y. Let D_e^G, S_x^G, S_y^G be the
three actual Gaussian quadratic forms in (2) of the other
note, so their matrices A_e,B_x,C_y have bounded entries
on uniformly bounded sets of face/color coordinates.
No equivalence of overlapping patches is assumed.
In the exact coefficient `G(e,x,y)=64 Tr(K A_e K B_x K C_y)`
there is a covariance edge between *each* pair of patches:
expanding the trace, the three matrix factors A_e,B_x,C_y
use entries only in their own patches. Equation (1) and
finite-cardinality bounds therefore imply
```
 |G(e,x,y)| ≤ C F(x−e) F(y−x) F(e−y),
 F(z)=(1+d_T(0,z))^(-4).                          (2)
```
Factors between overlapping patches simply cost C. This
is the leading **contact-subtracted** coefficient and
retains all true source centering; disconnected pairings
would not have the three-edge product.

For periodic graph distance, `(F*F)(x)≤C F(x) log(2+d_T(0,x))`
uniformly. To verify it at r=d_T(0,x)>0, use the two regions
where y is within r/2 of 0 or x. One factor costs C F(x)
and the other sums to C log(2+r) since balls in a four-torus
have size at most C R⁴. Else, both distances are ≥r/2.
For d_T(0,y)≤2r use the ball cardinality and the product
bound O(r^-8); outside this ball, both distances are
comparable to d_T(0,y), and the r^-8 tail costs O(r^-4).
For r=0 use the summability of F². Applying the same
bound to (2) and summing gives
```
 Σ_(x,y) |G(e,x,y)| (1+d_T(e,x)+d_T(e,y))^s ≤ C_s,   0≤s<4 .
```
At s=4 the same argument gives `O((1+log N)²)`;
no claim of a uniform fourth moment. All these are actual
leading-coefficient statements. In particular the third
root moment is uniformly summable even if the two source
patches are far apart.

The error in the fixed-roster signed limit (2) of the first
note has no **summable** spatial envelope from this
calculation. The qualitative #528 result is only used on
the prescribed one/two fixed time intervals there; it
does not permit summing an o(1) over all placements. We
do not apply (2) to the full rational cofactor, derivative
contacts, physical all-AP heat, or untruncated growing
temporal reads. No D06 or grade change.
