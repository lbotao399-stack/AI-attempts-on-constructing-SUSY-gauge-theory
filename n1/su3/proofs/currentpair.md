# Fixing the pair of supercurrents on every diagonal

OpenAI Codex, 2027-01-01. E13.2, E15.2, E16.2.
Compare [the two-divergence test §2](../../research/overlap_adjoint_20261205/overlap_schedule_pair_contact_dec27.md).
Use the second polynomial prescription throughout,
in particular on labels odd under colour conjugation.
The shell calculation here is [tensor](tensor.md) with
[normalization](normalization.md). First use $J,\bar J$
in units with mixed translation coefficient one.
For the physical pair multiply every right hand
side below by two.

## 1. The two readings

Suppress $\alpha,a$ on $t^\rho_{\alpha a}$.
For $h(x,y)$ write $h|$ for restriction to the
diagonal, and let $B_{\mu\nu}(h)$ denote the
product of $\bar J_{\mu a}(x),J_{\nu\alpha}(y)$
in that order. In the prescription below its
two contractions are
\[
 \begin{split}
 B_{\mu\nu}(\partial^x_\mu h)
 &= t^\rho T_{\nu\rho}(h|)
     +\tfrac12 K_{\mu\nu}((\partial^x_\mu h)|),\\
 B_{\mu\nu}(\partial^y_\nu h)
 &=-t^\rho\widetilde T_{\mu\rho}(h|)
     -\tfrac12 K_{\mu\nu}((\partial^y_\nu h)|),\\
 T&=\Theta+C^1/2+C^3/4,\qquad
 \widetilde T=\Theta-C^1/2+C^3/4,\\
 K_{\mu\nu}&=t^\mu R_\nu-t^\nu R_\mu .                              \tag{1}
 \end{split}
\]
A derivative of a field uses minus the derivative
on its whole restricted test. For $J_{\mu\gamma}(x)
J_{\nu\alpha}(y)$ use $Q_\gamma J_{\nu\alpha}$
and $-Q_\alpha J_{\mu\gamma}$ in the first terms
and zero in place of $K$. Explicitly the first
output contracted with $t^\nu_{\beta b}$ is
\[
  {2r\over3}(\epsilon_{\alpha\beta}\partial_{\gamma b}
             +\epsilon_{\gamma\beta}\partial_{\alpha b})\bar\varphi
                                                                    \tag{2}
\]
by tensor (5), with the conjugate rule there for
the other chirality. These formulas describe a
block containing only the two names. With further
positions use §3 also.

Before the numerical change of normalproducts §2
allow numbers and unknown $c,c'$ in place of the
two $K/2$ in (1). This exhausts the possibilities
by contacts (1)–(2), moving the total derivative
to the field. Indeed the output bound is four,
so the derivative terms have weight three and
a number has order at most four. Take $h=f\otimes g$
with $f=1$ around $g$ for the first test. The
separated action on the middle current is exactly
that of tensor §3 beside every polynomial exterior
by exterior §3. The scalar is fixed by selection (5).
For the second test reverse the roles and the
two odd positions. These determine the two first
terms modulo nulls. Use the actual symmetric
representative of momentum §1 and the stated
derivatives for these terms. A change from a
representative by a null uses contacts (1) on
larger sets. This argument detects all coefficients
without generating charge-conjugation odd fields
by charge-conjugation even ones.

## 2. An invariant sum and its splitting

Insert $\partial_\nu^y\Psi$ into the first and
$\partial_\mu^x\Psi$ into the second contraction.
By conservation of both tensors and commuting
the two test derivatives, the field part satisfies
\[
  (c+c')_{\mu\nu}((\partial_\mu^x\partial_\nu^y\Psi)|)
     = t^\rho C^1_{\mu\rho}(B_\mu),\qquad
                       B_\mu=(\partial_\mu^x\Psi)| .               \tag{3}
\]
We work modulo numbers. In fact the sum of the two
test gradients is the gradient of $\Psi|$, so only
$T-\widetilde T$ remains. The mixed derivative
equals $\partial_\nu B_\mu-S_{\mu\nu}$ where
$S_{\mu\nu}=(\partial_\mu^x\partial_\nu^x\Psi)|$.
Both $B$ and symmetric $S$ are arbitrary by the
linear and quadratic Taylor terms in $x-y$ at
fixed $y$. Substitution of $K$ gives (3) by
antisymmetry and $-\partial_\nu K_{\mu\nu}
=t^\rho C^1_{\mu\rho}$.

For the difference from $K$, varying $S$ kills
the symmetric part since no weight-three field
is null. Varying $B$ kills its divergence.
For the charged scalars their gradients are
independent modulo nulls by low §1 and the
distinct residues. For the vector, the only
possible free relation among first derivatives
is divergence. Indeed at timelike total momentum
the free two-spinor test spans the transverse
space by low §3. A matrix mapping every timelike
vector to its own line is scalar by polarization.
Equivalently this tests the two form projections
and the traceless symmetric part separately.
These projections stay injective in the scaled
comparison. The remaining trace is nonzero by
anomalies §3. For injectivity here one can also
use the separated continuous rotations of covariant,
since the trace, two forms and traceless symmetric
part are inequivalent. Thus the difference vanishes.
For equal chirality (2) is symmetric in the two
charge indices and divergence free. The right
side of (3) is zero and $c+c'=0$.

Apply one finite partition substitution **before**
momenta (1). On each mixed pair add the field
$(K/2-c)_{\mu\nu}(h|)$ and on each equal pair
$-c_{\mu\nu}(h|)$, extending by the graded shuffle.
This is allowed at weight $7/2+7/2-4=3$. It adds
the indicated coefficient to $c$ and subtracts
it from $c'$. For identical chirality $c'$ is
the exchanged $c$ by the two odd signs, so the
new coefficient is alternating. Exchange and
reflection preserve the symmetric split since
they exchange the readings with the signs of
the two contractions. Equivalently average the
change with its reflected and finite rotated
images. They give the same two readings. The
change uses the invariant pair coefficients only,
so it preserves the order-six law and the singlet
condition. It is invertible by descending list
size. All disjoint applications are included.

## 3. Numerical terms and larger sets

Run momenta and normalproducts with this change
included in the base list. Their estimates permit
it by momenta §1. In (1)–(2) all field terms
spend exactly four units counting derivatives.
In particular a neutral weight-three vector has
the wrong inversion for the neutral tensor, and
the two charged scalars have the wrong inversion
for the equal-chirality flux. The charged scalar
itself can occur on a first derivative test.
Thus the single-incident field terms use index
zero in normalproducts (2). Equation (5) there
kills the numbers without changing these field
coefficients, proving (1)–(2). The same argument
applies to a derivative of a restricted test after
its Leibniz expansion.

For an ordered list sum over every nonempty
incident subset $A$ of the remaining names. Use
the detectors of contacts §2 in increasing size
with the normals of nested §2 at **all** root
orders. At one current take (1)–(2), moving
any representative difference to the next sets.
For a larger set subtract all proper terms,
then multiply its detecting vector by the inverse
of the fixed detector matrix. This determines
the field and numerical tensors even for the
new $d$-dependent labels. In this algorithm
the finite pair substitution is either included
by conjugation of the partition rules or made
on the tested moments first. Use (2)–(6) of
normalproducts last. These instructions give
finite equations for each coefficient.
For example with $m$ further unindexed currents
alone the available degree is $(9-m)/2$.
At $m=2$ one can still have a weight-$7/2$
field, at $m=3$ a weight-three field, and at
$m\ge4$ there is no field. Numerical terms,
including those arising upon equation reduction,
use the full degree budget. No size cutoff
applies with arbitrary higher spectators.

A null contact replacing one of the first
outputs in a larger list is reduced by nested
(1)–(2). The terms remaining after interchanging
two reductions vanish on the separating tests
by that identity. Pair substitution and numerical
subtraction conjugate the entire rule, so this
includes intersecting and contained blocks.
The ordered lattice realization is transpose
(1)–(3), with all labels of each changed block
kept together. A pair change itself has diagonal
support and its physical entries have the same
bounds as any other weight-three field. These
are distributional equations. A gauge generator
on these singlets gives zero by anomalies §1.
On a plateau $K$ drops out, both improvements
integrate as antisymmetric potentials and (2)
gives the actual scalar surface term of surface
§1. Its charge limit in the vacuum representation
uses the separate operator estimates there.
