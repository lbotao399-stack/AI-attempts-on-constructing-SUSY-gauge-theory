# Exact covariant extraction from a complete marked output

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
extraction agent. C13 algebraic and quantitative interface.**

**Scope qualification.** This is the conditional atomwise-invariant
scheme. Its local scalar jet bound requires actual atomwise gauge
covariance as a function of the physical coarse field. Joint covariance
in an auxiliary staircase base and that field does not establish this
premise, and it has not been proved for the guarded contour atoms.
The actual complete-output prescription is
[full_output_finite_cutoff_extraction.md](full_output_finite_cutoff_extraction.md),
which tests the full physical logarithm and includes a separate
orientation-odd test and a small-torus prescription. Its quantitative
gauge bound replaces the conditional scalar bound below in that
application. The present conditional theorem and its exact checks
remain useful independently.

This is an extraction theorem for a complete connected output with a
proved joint coefficient norm. It applies to the full compact output
when that norm and the stated atomwise covariance premise are supplied.
It does not substitute a fixed-real-background bound for that premise.
The exact forest transformation, every original source, all winding
terms and the complete remainder are retained.

## 1. Input, support convention and the 68 retained local coefficients

Let `V` be the exact connected logarithm under consideration, including
its scalar coefficient, all retained fermion degrees and all original
marks. Known reference terms can be included in `V` with their own
explicit bounds; alternatively apply the theorem to the correction and
add their exactly extracted coefficients afterwards. A vacuum scalar
normalization omitted from the input norm must first be written
separately with its actual value. It is never inferred to vanish.

Assume that `V=sum_Y V_Y` is the actual connected-support representation,
with coefficientwise norm at support weight `4a`, retained radius two,
coarse link radius `rho>0` and the declared positive mark radii bounded
by `epsilon`. The norm sums the absolute canonical Taylor/Grassmann
coefficients, including degree zero, before taking the rooted supremum.
The bound is uniform on the actual coarse background domain and compact
root frames. It is the full norm needed by the previous
[`complete_coefficient_extraction.md`](../../stage40_20261124/extraction/complete_coefficient_extraction.md),
not a multilinear operator norm or an individual-source bound.

Use coarse cells as the support vertices in this note. This conversion
from the proved fine-site convention is explicit: map a connected fine
support to the set of cells it meets. The image is connected, its
cardinality does not increase, and a fixed coarse root has at most 81
possible fine roots in its cell. Thus `epsilon=81` times the given
fine-root bound is a sufficient coarse-root input here. Original fine
source coordinates keep their separate labels and radii within their
cells; they are not combined.

The displayed family is gauge covariant atom by atom, and its support
grouping is covariant under coarse translations. These are properties
to check in the input construction. They hold for closed complete
matrix words and gauge-covariant integrations with their actual supports;
they are not obtained by replacing the field space by invariant fields.

Call a support nonwinding if all of its graph cycles have zero winding
on the coarse torus. Such a support has a consistent lift of its
vertices and edges to the covering lattice once one vertex is fixed.
Every shortest path in it has length at most `|Y|-1`. Keep every atom
with a winding support, with all its original coefficients, in the
remainder. This is a declared local extraction convention. It changes
no coefficient of the complete density and makes no identification of
different holonomy sectors.

For the source-free local terms use the full Majorana column `chi`,
the pinned charge matrix `C`, the pinned gamma matrices, and the actual
covariant central derivative `(T_rho-T_rho^dagger)/2`. The basis contains
one vacuum coefficient, six mass coefficients, forty one-derivative
coefficients and twenty-one curvature-pair coefficients. The six mass
Clifford matrices are

\[
 \mathbf1,\quad
 \gamma_0\gamma_1\gamma_2,\quad
 \gamma_0\gamma_1\gamma_3,\quad
 \gamma_0\gamma_2\gamma_3,\quad
 \gamma_1\gamma_2\gamma_3,\quad
 \gamma_0\gamma_1\gamma_2\gamma_3.                            \tag{1}
\]

For each derivative direction `rho=0,1,2,3`, the ten matrices are

\[
 \gamma_0,\gamma_1,\gamma_2,\gamma_3,
 \gamma_0\gamma_1,\gamma_0\gamma_2,\gamma_0\gamma_3,
 \gamma_1\gamma_2,\gamma_1\gamma_3,\gamma_2\gamma_3.          \tag{2}
\]

The corresponding complete operators are `chi^T C Gamma chi/2` and
`chi^T C Gamma nabla_rho^c chi/2`, with the identity on all three color
coordinates. `Gamma` in this sentence means the individual displayed
matrix from (1) or (2), not a restricted spinor space.

Use the original anti-Hermitian clover curvature, now on the coarse
lattice, with its exact normalization

\[
 F_{\mu\nu}(x)=\frac18
       \sum_{p\in\mathrm{clover}_{\mu\nu}(x)}(U_p-U_p^{-1}).
                                                               \tag{3}
\]

Each of its four loops is based at `x` and has the same orientation.
Their four step lists are the ones in
[`current_and_ward.md`, equation (4)](../../stage30_20261124/wilson/ward/current_and_ward.md).
For the ordered planes `01,02,03,12,13,23`, the twenty-one gauge
operators are the fundamental traces of the following complete pairs:

\[
\begin{array}{llllll}
 (01,01)&(01,02)&(01,03)&(01,12)&(01,13)&(01,23)\\
 (02,02)&(02,03)&(02,12)&(02,13)&(02,23)&\\
 (03,03)&(03,12)&(03,13)&(03,23)&&\\
 (12,12)&(12,13)&(12,23)&&&\\
 (13,13)&(13,23)&&&&\\
 (23,23)&&&&&
\end{array}                                                    \tag{4}
\]

For example `(01,23)` means `tr_2(F_01(x)F_23(x))` with both factors
based at `x`. Every representative in (1)–(4) is an actual gauge-covariant
finite-lattice expression. Its full nonlinear link dependence is used.

## 2. The mass and kinetic prescription, with the exact thermal lift

Take the source-free quadratic coefficient of every nonwinding support
at the identity coarse field. Keep all ordered endpoint occurrences.
For each pair distribute its coefficient equally over the complete
family of shortest paths inside its support. This family is preserved
by translation and path reversal, including all ties. Lift each path
from its first endpoint. When its lift crosses the temporal seam,
multiply the assigned coefficient by the compensating sign
`(-1)^(temporal winding of that lift)`. Together with the allowed
thermal Fourier phase this gives exactly its original matrix entry.
No physical zero temporal momentum is asserted.

The resulting full auxiliary symbol is `M(p)`. Its actual thermal
momenta reproduce the original nonwinding quadratic kernel. Its value
and first derivatives at zero are coefficient functionals defining
this extraction scheme. The ordered matrix counts each canonical
quadratic monomial twice, whereas the input retained radius contributes
four. Exactly as in the previous complete extraction proof,

\[
\begin{split}
 \|M(0)\|&\le\epsilon/2,\\
 \|\partial_{p_\rho}M(0)\|&\le\epsilon/(2a),\\
 \sum_{\text{endpoint/path occurrences at a fixed first site}}
       |\text{lifted displacement}|_1^k\,
                \|M_Y(x,y)\|
       &\le\frac{k!}{2a^k}\epsilon\qquad(k\ge0).
\end{split}                                                    \tag{5}
\]

The common input weight is `4a`; using only `a` in this moment estimate
leaves support margins. Restricting to nonwinding supports reduces the
nonnegative coefficient sum.

Path reversal gives the Majorana transpose condition on `M(0)` and
the opposite condition on `partial M(0)`. Constant color rotations
give the invariant identity on all three colors. The exact transpose
formula

\[
 (C\gamma_{\mu_1}\cdots\gamma_{\mu_k})^T
     =-(-1)^{k(k+1)/2}
                   C\gamma_{\mu_1}\cdots\gamma_{\mu_k}
                                                               \tag{6}
\]

therefore leaves exactly (1) for the mass and (2) for each derivative.
For each displayed matrix its coefficient is the full spinor-color
trace against its adjoint divided by twelve, applied to `M(0)` or
`(1/i) partial_{p_rho}M(0)`, respectively. This is a coefficient
calculation on the complete matrix. Every other matrix coefficient
and every field coordinate remains in the exact identity below.

The normalized traces and (5) give

\[
 |\text{each mass coefficient}|\le\epsilon/2,
 \qquad
 |\text{each kinetic coefficient}|\le\epsilon/(2a).
                                                               \tag{7}
\]

The actual covariant representatives use the central difference, whose
flat symbol is `i sin p_rho`. Thus the flat local symbol subtracted is
`M(0)+sum_rho sin(p_rho) partial_{p_rho}M(0)`. The difference from the
complete `M(p)` is retained exactly. Its value and first derivative at
zero vanish. The inequalities
`|exp(i t)-1-i t|<=t^2/2` and `|t-sin t|<=t^2/2`, together with
(5), bound its full operator norm for real `p` by

\[
 \left(\frac{\epsilon}{2a^2}+\frac{\epsilon}{4a}\right)
                              |p|_\infty^2.                 \tag{8}
\]

This estimate concerns the full difference of kernels, not a restricted
set of momenta or spinors. Its winding part has been retained separately.

## 3. All twenty-one curvature coefficients before summing densities

Let `v_Y(U)` be the source-free scalar coefficient of a nonwinding
atom. For each possible base point `x in Y`, give it weight `1/|Y|`.
Use the consistent lift of `Y` based at `x`; write the lifted integer
coordinates of an edge's starting point relative to `x` as `r`.
Their one-norm is at most `|Y|-1`.

The following six-parameter test is solely a coefficient functional.
It does not restrict the physical gauge field. Take the fixed full
fundamental generator `T=-i sigma_3/2`, so `tr_2(T^2)=-1/2`.
For the six independent antisymmetric numbers `t_mu_nu`, define
test links on the lifted support by

\[
 U_{(r,\mu)}(t)
   =\exp\left[\frac T2\sum_{\nu=0}^3
                                   t_{\nu\mu}r_\nu\right],
 \qquad t_{\nu\mu}=-t_{\mu\nu},\qquad t_{\mu\mu}=0.
                                                               \tag{9}
\]

The four edge exponents around every positively oriented plaquette in
plane `mu nu` add exactly to `T t_mu_nu`. The same holds for every
one of its four clover loops. Consequently

\[
 F_{\mu\nu}(t)=\sinh(Tt_{\mu\nu}),\qquad
 [t_p t_q]\operatorname{tr}_{\mathbf2}(F_pF_q)=-\frac12
 \quad(p\le q),                                             \tag{10}
\]

where the bracket means the coefficient of that indicated degree-two
monomial. There are no other degree-two monomials in that representative.
Thus these twenty-one normalized jets have exactly diagonal coefficient
matrix `-1/2` and inverse `-2`.

Let `partial_p` differentiate the test parameter belonging to plane `p`.
The contribution at anchor `x` to the coefficient of the pair `(p,q)` is

\[
 -\frac{2}{|Y|(1+\delta_{pq})}
     \left.\partial_p\partial_q v_Y(U(t))\right|_{t=0}.
                                                               \tag{11}
\]

Here `delta_pq` is one for equal planes and zero otherwise. Sum (11)
over the actual nonwinding atoms containing `x`. Translation covariance
makes the resulting coefficient independent of `x`. The vacuum
coefficient is defined with the same anchor weights from `v_Y(1)`.
The winding scalar constants stay in their exact winding atoms.

The color test in (9) suffices because a quadratic invariant of two
full adjoint vectors has precisely the invariant color bilinear form.
This follows directly from invariance under all three-dimensional
rotations: a matrix commuting with every rotation is scalar. All
three physical color directions remain present in (3)–(4).

There is an explicit complete norm bound. The sum of the absolute
linear test-coordinate coefficients of any one link in (9) is at most
`|Y|/2`. Substitution of all six test variables at radius
`2 rho/|Y|` therefore stays within the original full coefficient norm
at radius `rho`. The sum of all degree-two test coefficients is at
most `|Y|^2 ||v_Y||/(4 rho^2)`. After the factor two and the anchor
weight in (11), the sum of its twenty-one coefficient contributions
is at most `|Y| ||v_Y||/(2 rho^2)`. Finally
`|Y| exp(-4a|Y|)<=1/(4a)` proves

\[
\boxed{
 \sum_{p\le q}|\text{curvature-pair coefficient}_{p,q}|
       \le\frac{\epsilon}{8a\rho^2}.}
                                                               \tag{12}
\]

This tests the local scalar atoms before they are summed. In particular
the three complementary-plane pairs `(01,23)`, `(02,13)`, `(03,12)`
are all retained. Their orientation-odd linear combination is not
declared zero because a summed flat gauge two-point symbol cannot see
an integrated total derivative. Equation (11) fixes a local extraction
convention; it does not infer a global topological-sector weight from
that perturbative convention.

## 4. Why these jets include every bulk term of dimension at most four

Here dimensions have their original meaning: a covariant derivative
has dimension one, curvature has dimension two and a Majorana field
has dimension three halves. The assertion below concerns the local
bulk jet modulo integrated total derivatives. It does not assert that
the exact lattice remainder consists of a finite polynomial.

There is a direct covariant jet calculation. On a nonwinding local
patch make the exact radial gauge change based at its chosen anchor.
For a smooth local connection used to compute jets, parallel transport
along each radial line defines this gauge change. It retains the full
connection and all spinors. In that gauge the identity

\[
 z^\nu A_\nu(z)=0,
 \qquad
 A_\mu(z)=\int_0^1 t z^\nu F_{\nu\mu}(tz)\,dt              \tag{13}
\]

is exact. To verify it, contract the curvature identity with `z`;
the radial condition eliminates its commutator term and gives
`z^nu F_nu,mu=z^nu partial_nu A_mu+A_mu`.
Integrating the derivative of `t A_mu(tz)` proves (13).
All curvatures and spinors are expressed in this same transported
frame. The constant and first spinor jets used below agree with
their covariant jets at the anchor. Higher symmetrized radial Taylor
jets have the covariant form supplied by (13); nonsymmetrized higher
covariant derivatives retain their curvature commutators. Every
such higher term remains in the exact remainder.

For a formal spacing equal to `t^2`, a link logarithm first contributes
at order `t^4`; its coefficient is exactly the linear connection in
(9) with the full curvature matrices in place of `T t_mu_nu`.
The scalar atom is invariant under arbitrary constant root rotations.
Its first derivative at identity links is consequently an invariant
linear functional of one adjoint color vector and is zero. Therefore
every linear-link contribution, including the higher covariant
derivatives of that single curvature, is zero. Through order `t^8`
the only nonconstant scalar contribution is the quadratic invariant
of two curvatures. Equations (9)–(11) extract every one of its twenty-one
coefficients.

Scale the complete Majorana test column by `t^3`. Its constant jet
contributes at order `t^6` to a quadratic atom and its first covariant
derivative at order `t^8`. A connection or curvature correction to its
transport starts only at order `t^10`. Hence the quadratic jets through
dimension four are exactly the flat mass and first-displacement
moments used in (5)–(7). Formula (6), followed by exact integrated
summation by parts for the covariant central difference, gives the
six and forty matrices already listed. For a constant coefficient,
the opposite transpose classes give a symmetric full Majorana matrix
and their integrated Grassmann two-form is exactly zero.

Four or more Majorana factors first contribute at order `t^12`.
Gluino parity excludes an odd source-free number. One curvature
with two Majorana factors first contributes at order `t^10`.
These are statements about the complete local jet, not discarded
interactions. The exact residual after subtracting (1)–(4) remains.
The finite-jet argument is justified under the infinite support sum
by the same support moments as (5) and (12); every required moment
is bounded by `k! a^(-k)` times the input norm.

Thus the nonwinding local bulk jet of the remainder has no missing
coefficient of dimension at most four. No such jet assertion is made
for a winding atom; it is kept whole. Neither arbitrary holonomy nor
topological-sector information is replaced by a local Taylor test.

## 5. Exact normal form and a complete bound on the remainder

Define `V_local` to be the vacuum term and the sixty-seven nonconstant
operators (1)–(4) with the coefficients just computed. Define the
remainder by the exact identity

\[
                        V=V_{\rm local}+V_{\rm remainder}.
                                                               \tag{14}
\]

Every operator in `V_local` is gauge invariant after its full spinor,
color and site contractions. Therefore the remainder has exactly the
same gauge covariance, source transformation and parity as `V`.
This is addition and subtraction of explicit operators within the
same complete field algebra. The density is unchanged.

For completeness there is a direct bound in the original coefficient
norm, at support exponent `a` and unchanged positive variable radii.
The pinned charge and Clifford matrices are unit-phase permutation
matrices on the full spinor coordinates. At retained radius two each
mass representative has coefficient norm at most `24 exp(a)`.
A central-derivative representative has at most two directed terms
per anchor. Each costs at most `36 exp(3 rho)` before its support
weight; at most three anchors can contribute at a specified endpoint.
Thus `216 exp(3 rho+2a)` is a sufficient rooted bound for each such
representative, keeping all nine adjoint matrix entries.

For the gauge representatives the complete fundamental coefficient
majorant of one clover curvature is at most `exp(6 rho)`.
The trace of its product with a second curvature is at most
`2 exp(12 rho)`. Two clovers based at a common site have at most
seventeen sites in their support. A given site can occur in clovers
based at no more than `5^4=625` possible anchors. Consequently
`1250 exp(12 rho+17a)` bounds every rooted curvature-pair representative.
Using (7), (12), and the bound `epsilon` on the vacuum coefficient gives

\[
\boxed{\begin{split}
 \|V_{\rm remainder}\|_{a,2,\rho,\text{marks}}
 \le\epsilon\biggl[
    2+72e^a
      +\frac{4320}{a}e^{3\rho+2a}
      +\frac{625}{4a\rho^2}e^{12\rho+17a}
                  \biggr].
\end{split}}                                                   \tag{15}
\]

This conservative bound controls the exact nonlinear remainder. It
does not assert a norm contraction or an interacting many-step
renormalization induction.

All original-source coefficients stay in that remainder because the
subtracted operators are source free. Every retained degree at least
three is also unchanged. In particular, at any positive retained
radius `h_chi<=2`,

\[
\begin{split}
 \|\text{all retained degrees at least }n\|_{a,h_\chi,\rho,\text{marks}}
     &\le(h_\chi/2)^n\epsilon\qquad(n\ge3),\\
 \|\text{all source-free retained degrees at least four}\|
     &\le(h_\chi/2)^4\epsilon.
\end{split}                                                    \tag{16}
\]

The source-marked sector includes the mixed odd retained degrees.
Every individual coefficient bound is obtained by dividing the same
complete bound by its positive variable-radius weights. There is no
maximum retained degree assumed independently of the volume.

## 6. The actual forest law and the remaining analytic premise

The microscopic coordinate symmetries act on the full blocked density
with the exact forest and gauge-kernel insertions. For the original
forest average `Q` and its transformed average `Q'`, the complete
normalized Majorana kernels obey

\[
 K_{Q'}=K_Q\exp\left[
       \sqrt3\,\chi^TC(Q'-Q)\lambda
       -\frac12\lambda^TC(Q'^\dagger Q'-Q^\dagger Q)\lambda
                    \right].                                \tag{17}
\]

The first term is the source substitution
`eta -> eta-sqrt(3)(Q'-Q)^T C chi`. The second is its full even
fine-field insertion. The ratio of the two normalized gauge kernels
remains inside the same compact gauge integral. Equations (17) and
that ratio are identities before fine integration, including saturated
source coefficients; neither requires division by a physical retained
Pfaffian. Their complete derivation and the exact nonintertwining
81-site example are in
[`forest_symmetry_and_channels.md`](../../stage40_20261124/extraction/forest_symmetry_and_channels.md).

Apply the coefficient functionals above to the resulting complete
identity, including its entire remainder. This gives the actual
transformation law for the extracted coefficients. It does not impose
the ordinary coordinate law on the retained quadratic kernel alone.
Accordingly all 68 conservative channels are retained until the actual
identity supplies any further exclusion or relation. Their list is
complete under gauge invariance and gluino parity; it is not a claim
that 68 independent real physical couplings are generated.

The theorem proves the covariant normal-form and all-degree extraction
interface. Its input still has to be the full normalized compact
output with the stated positive coarse analytic radius and complete
rooted norm. A full compact theorem only at fixed real coarse fields
does not supply derivatives in (11) or the uniform joint remainder
bound (15). A radius shrinking with the coupling is not silently
identified with a previously fixed radius. The next-scale physical
input-class condition is also a separate question.

**C13 receives completion credit only after the actual full-output
joint norm satisfies this premise.** The present exact extraction
does not replace that remaining integration theorem.
