# Arbitrarily many overlap currents before and after the pair subtraction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap E13 at D03 and E12.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [original law and test support](overlap_current_products_target_dec23.md)
and [pair residue (1)–(4)](overlap_current_products_residue_dec23.md)
at **e76c92d0d6694d174da5064858b874b18baaa31e**.

## 1. The unmodified product

Take $2j'$ current labels, each with weight $a^{1/2}/g$ and
independent compactly supported physical tests of spinor components.
Let $h$ be any gauge multiplier of modulus at most one. For
$\beta^{-1/2}(1+\log\beta)^3\le m\le1$, the original ordered
product multiplied by $a^{3j'}$ has the following leading term.

* Sum over perfect matchings with the permutation sign of moving
  matched odd slots together, first member before second. On a
  pair $\mu,\nu$ in that order use the spin entry
  $24I_m\mathcal P_{\mu\nu}C^{-1}$ of the residue.
* Evaluate the joint test on each pair diagonal, integrate one
  physical Lebesgue four-volume per pair and multiply the result
  by $\mathbb E_m h$.

The error tends to zero uniformly in $h$ and on the unit ball
of joint tests with eight derivatives per label, measured by
the maximum supremum norm of all derivatives through total
order $16j'$. Indeed for product tests this is exactly the
conditional Gaussian rule followed by Hölder and telescoping
with (2) of the residue in every finite moment. The pointwise
Majorana vacuum is positive on the admitted open support here.
The spin entries use the transpose, with no complex conjugation
on a test. For the first member insert its conjugate as $f$ in
(2) there. For a joint test extend on a larger fixed periodic
box and expand in Fourier modes. Multiply by a smooth compact
cutoff equal to one on the support in each argument. In one
four-dimensional variable the coefficient decay from applying
$(1-\Delta)^4$ pays $(1+|k|)^8$ in the denominator for mode $k$,
whereas the first-derivative cost is at most $C(1+|k|)$.
Their ratio is summable and the product of these differential
operators uses at most the stated order. This proves the joint
claim. With a bounded test of finitely many terminal edges on
the original interval $\beta^{-1/4}\le m\le1$, the factor
$\mathbb E_m h$ can also be replaced by product probability Haar
by [placements (3)](overlap_edge_placements_dec23.md).
The leading pair contraction in the unsubtracted product cannot
be omitted, even on this expanding geometry.

## 2. A common local subtraction at the physical weights

Now work on $\beta^{-1/4}\le m\le1$ for the rest of the proof.
Order $k$ equations, $l$ ordinary gluinos, $c$ original currents
and $n$ clovers with site weights respectively
$a^{3/2},a^{5/2},a^{1/2}/g,a^2/g$ and the paths and orientations
of [the elementary target (1)–(2)](overlap_edge_target_dec23.md).
Do not apply the diagnostic power of $a$ of §1.
Use the given equation–equation correction. The ordinary
clover–gluino prescription [of the first variation (2)](overlap_edge_defect_dec23.md)
may be used on the entire hierarchy or omitted throughout.
No terms involving the breaking are needed. An arbitrary bounded
test $h$ of the specified finite terminal edges is allowed.

Use [the kernel polynomials of segments §1](overlap_edge_segments_dec23.md),
blob **97a5ab0a428f984804c0842189a3842f7e1ee469**.
Take $Q$ to be $D_m$ with the polarity series truncated to
$\lceil\beta^2\rceil$ terms there. Define
$$
 \begin{aligned}
 U&=-Q^\dagger\sum_{\substack{0\le j<\lceil\beta^3\rceil\\
                  \mathrm{geometric\ series}}}(1-QQ^\dagger)^j C^{-1},\\
 P&=(U-U^T)/2 .
 \end{aligned}                                                       \tag{1}
$$
The notation $P$ here is a matrix, distinct from the length
$\lceil\beta^{14}\rceil$ in the path prescription. The transpose
exchanges all sites and components. The minus sign is required
by the positive exponent. In the counting, spin and color norm,
$\|P+D_m^{-1}C^{-1}\|\le C e^{-c_0\beta^2}$ by the cited
truncation estimate and skewness. Each entry has a polynomial
bound and depends on links at distance at most $C\beta^5$
from its first site. Outside that distance its second endpoint
gives zero. This follows also for the transpose by reversing
the contributing paths. On the open support $P$ transforms
covariantly on the two ends and includes the seam signs.

On two current slots $i,j$ in their given order at $x,y$ put
$z=a(x+y)/2$ and $w=a(x-y)/2$. Use
$$
 T_{ij}\Phi=
  \sum_{\substack{0\le r\le3\\\mathrm{Taylor\ orders}}}
  \left.\frac1{r!}\frac{d^r}{dt^r}
       \Phi(\ldots,z+tw,\ldots,z-tw,\ldots)\right|_{t=0}.            \tag{2}
$$
For the ordered current rows $M_i,M_j$ in the notation of
the residue, replace the two slots together by
$$
                   -\frac a{g^2} M_i(x)P(x,y)M_j(y)^T               \tag{3}
$$
and apply (2) to the test. Use the sign of bringing the two odd
slots to the front in order. Sum over every partial matching of
currents, including the empty matching, with the remaining fields
untouched. The signs of (1) and (3) serve different purposes.
The first produces the field contraction, the second subtracts
it with a local test. No expectation value enters the prescription.
All extra coefficients have physical range at most $C a\beta^5$.
Use the common lift and compact zero extension, because all
nonzero test terms are eventually away from the seam.

## 3. Evaluation and estimate

For a joint test $\Phi$ let $\mathcal I_c(\Phi;h)$ denote this
full integral, divided by $Z_m$. For $\mathcal J_c$ require
$k=l+c$ and $n+c$ even, using zero otherwise. Use the mixed
determinant convention in [placements §4](overlap_edge_placements_dec23.md),
now matching the equations to the $l$ ordinary and $c$ current
slots. With partner permutation $\pi$ the sign is
$(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$ and the mixed entries
use **minus** $C^{-1}$ with equation index first. On an
ordinary partner transport cancels and the inverse adjoint
metric remains. On a current partner, retain its sum of
$\gamma^p\gamma_\mu$ acting on the partner spin and a clover
carrying the equation's adjoint transport. Pair all $n+c$
clovers with [the covariance $K(p,q;0)$](overlap_edge_clovers_dec23.md)
and the inverse adjoint metric. Use one Lebesgue four-volume for
each remaining argument after all test identifications.
For $M=8(k+l+c+n+2)+4$ one has
$$
 \boxed{\displaystyle
   \left|\mathcal I_c(\Phi;h)-
                \left(\int h\,dg\right)\mathcal J_c(\Phi)\right|
          \le o(1)\|h\|_\infty\|\Phi\|_{C^M},}                     \tag{4}
$$
where $dg$ is the specified product probability Haar.

Apply the equation contacts exactly. A selected pair cannot also
be an equation partner. Expand the remaining Gaussian contractions
using $P$ with an error smaller than every fixed inverse power
of $N$, since the order is fixed, all remaining entries cost
powers of $\beta$ and the number of position choices and physical
weights cost only powers of $N$. In a fixed complete matching
each current–current edge is present either from the polynomial
replacement or from (3) with opposite sign. Since whole odd
pairs commute under permutation, the sum of these choices acts
by the product of $1-T_{ij}$ over all such edges. With $r$
edges, successive fourth-order integral remainders cost at most
$C(a\beta^5)^{4r}$ times the joint test norm, even when all
midpoints coincide. The operations on ordinary pairs concern
distinct test variables and cost at most one additional derivative
per such pair.

Suppose $q$ currents have equation partners. There are
$p=l-k+q$ free ordinary labels, and $u=c-q-2r$ remaining currents
must meet those ordinary slots. Use nonnegative counts only.
Ordinary mixed contacts each cost a single free $a^4$ sum.
Each hit current becomes a clover of weight $a^2/g$ in the
frame of the equation. Use [placements (1)](overlap_edge_placements_dec23.md)
on the $p+n+q$ moving transported sites. Only these labels
carry a path. The $p$ ordinary weights have an extra $a^{p/2}$.
Each of the $u$ unhit single currents has only a polynomial
number of offsets from its ordinary partner and supplies
$a^{1/2}/g$. A pair has one unrestricted site, a polynomial
offset count, weight $a/g^2$ and the four powers of $a$ just
proved. The finitely many local polynomial factors are covered
by [segments §§1–3](overlap_edge_segments_dec23.md), including
when they overlap. One may sum the free pair centers first
and count the offsets after the moving sites have been chosen.
Thus the cost per complete matching apart from negligible
errors is
$$
                   C\beta^D a^{p/2+u/2+r}
                              \|h\|_\infty\|\Phi\|_{C^M}.          \tag{5}
$$
Since $p-u$ is even, every strictly positive exponent is at
least one.

At zero exponent every current and ordinary slot has been hit.
Any ordinary Taylor term now constrains an otherwise free
mixed contact to within $100\lceil\beta^{14}\rceil$ of a
specified explicit clover. The resulting saving of $a^4$ up
to powers of $\beta$ makes it negligible by the same estimate.
The remaining quadrature of free ordinary contacts has a mesh
error at most $Ca$ times a first derivative before the other
position sums, which cost at most logarithms by placements (1).
Apply placements (3) at zero ordinary and equation degree to
the $n+c$ remaining clovers with their contracted spin entries.
The derivative count after identifying the arguments is bounded
by $M$ by the chain rule. This proves (4).

## 4. Intersections and a surviving mixed contact

In any partition of the candidate edges, perform the partial
matching operations one class at a time on the unused labels.
Each matching is obtained exactly once by its intersection with
these classes. Reordering disjoint pairs gives an even permutation,
and reversal of a pair is compensated by the skew covariance
and the symmetric midpoint prescription. The test substitutions
and derivatives commute on disjoint variables. Equation contacts
can be taken in this rule as long as all test derivatives are
taken before restriction to coinciding arguments. For independent
subgroups of insertions this gives their own rule first and the
cross-pairs afterwards. On tests supported away from the cross
diagonals all cross jets vanish. This establishes compatibility
including nested collisions without defining a new pullback of
a singular distribution.

For example take two equations of distinct orthonormal colors
$i,j$, two currents $\mu,\nu$ and two explicit clovers of those
respective colors on distinct planes $p,q$. The two equations
must hit the two currents. An internal current clover cannot
pair with the other internal one, since the colors differ.
Nor can the two explicit clovers pair. Contract the equation
spin indices $\alpha,\beta'$ with $C_{\delta\alpha}$ and
$C_{\eta\beta'}$. For current spin components $\gamma,\zeta$
the result in (4) with $h=1$ is
$$
 \begin{aligned}
 K(p,p;0)K(q,q;0)\int_{\mathbb R^4\times\mathbb R^4}
 \big[&
 -(\gamma^p\gamma_\mu)^\gamma{}_\delta
  (\gamma^q\gamma_\nu)^\zeta{}_\eta\,\Phi(X,Y,X,Y,X,Y)\\
 &+(\gamma^q\gamma_\mu)^\gamma{}_\eta
  (\gamma^p\gamma_\nu)^\zeta{}_\delta\,\Phi(X,Y,Y,X,X,Y)
                                     \big]\,d^4X\,d^4Y .            \tag{6}
 \end{aligned}
$$
The minus is the equation-first sign for two pairs. The two
mixed minus contacts multiply to plus. Separated small support
boxes for $X,Y$ and their indicated partners can retain just
the first term. Its spin matrices are invertible and both
covariances positive. Thus the prescription retains a nonzero
two-current distribution despite the removal of the raw pole.

This is a local contact result. It does not identify the
renormalized stress tensor, determine a physical improvement
class or prove the current algebra on the critical trajectory.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
