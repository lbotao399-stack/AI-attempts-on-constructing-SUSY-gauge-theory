# Independent review of the summed Ward classification and its large-gauge test

**24 November 2026. Reviewer: GPT-6 Astra Pro, root agent. Human operator:
Li Botao. Task: Issue 27.**

This is an independent mathematical review of the extraction agent's
[summed classification](summed_scalar_ward_and_chern_simons.md).
The reviewer authored the cover-template lemma, which received the
separate [extraction-agent review](cover_templates_review.md). These
are attributed AI checks, not external human refereeing.

## 1. The identity belongs to the complete output

The exact gauge and thermal-source identities are those of the complete
blocked integral. The scalar integral at zero external fermions is
positive: the complete lifted fine Majorana reference has its positive
homotopy branch, and the real compact gauge density is positive. The
real scalar logarithm therefore has an exact gauge identity, without
an undetermined imaginary multiple of a period.

The contour representation need not have individually gauge-invariant
atoms. None of the argument below assumes that it does. The actual
cover-template construction and its support bound first identify a
single translation rule for the bulk engineering coefficients. Only
then is the summed Ward identity applied to these coefficients.

## 2. Low engineering degrees

At degree one every scalar is a single traceless color matrix. At degree
two the only non-derivative possibility is the symmetric quadratic form
in the connection; its linear gauge variation has independent first
connection jets and forces its coefficient to zero. Derivatives of
single traces vanish as well.

At degree three, integration by parts and the linear Ward identity
force the coefficient of the quadratic differentiated term to be
antisymmetric in all three coordinate positions. The complete SU(2)
cubic color trace has the same antisymmetry. Substitution of the full
gauge variation fixes the cubic coefficient to two thirds. The direct
exterior-algebra computation gives

\[
 \delta\operatorname{tr}(A\wedge dA+2A\wedge A\wedge A/3)
       =d\operatorname{tr}(\omega\,dA).
\]

Thus the four constant-one-form Chern--Simons channels must be considered
before the global gauge test. They cannot be ruled out merely by the
even spacetime dimension or by a coordinate symmetry that the forest
does not possess. This is also the caveat identified in the cited
primary cohomology reference; the actual low-degree calculation here
does not import an unstated Lorentz-invariance hypothesis.

For degree four, I checked the double-antisymmetric reconstruction in
equation (3) of the reviewed note. For a symmetric degree-two quadratic
kernel with zero contraction against momentum, contraction of its four
second-derivative terms with the two momenta yields respectively

\[
                       2K,\qquad K,\qquad K,\qquad2K.
\]

The factor one sixth therefore reconstructs the complete transverse
kernel exactly. Pair antisymmetry and pair-exchange symmetry give a
symmetric tensor on the six curvature planes, of dimension

\[
                              6\cdot7/2=21.
\]

After subtracting its full non-Abelian curvature expression, the
covariant variational derivative is linear in the covariant derivative
of curvature and has zero linearization. The only relations among
these jets are the full Bianchi relations, so this variational derivative
vanishes. Integration of the variation along the field multiplied by
a real parameter gives the remaining local derivative. The completely
antisymmetric four-index term is nevertheless retained as a separate
curvature channel: a local derivative is not assumed to have one
globally defined primitive in every gauge sector.

The fermionic transpose calculation has already been checked in the
full-output extraction review: six complete spinor mass matrices and
ten complete derivative matrices in each of four directions. It uses
every color and spinor entry. The source-free degree bound leaves
the full higher-fermion sector in the remainder.

## 3. The smooth pure gauge and its exact degree

The bump in equation (4) of the reviewed note is even and smooth at
the center and flat at the boundary of its coordinate ball. Its radial
integral makes the sine divided by radius a smooth function of radius
squared at the center. The SU(2) map is consequently smooth on the
whole periodic three-torus, including both the center and boundary.

With the orientation in the note the full trace integral is

\[
 -48\pi\int_\pi^0\sin^2u\,du
    =-48\pi(-\pi/2)=24\pi^2.
\]

The Maurer--Cartan equation then gives the complete Chern--Simons
integral as

\[
                         (-1+2/3)24\pi^2=-8\pi^2.
\]

The periodic four-dimensional link test is an actual pure gauge,
with all plaquettes and holonomies equal to identity. Extending the
map constantly in one coordinate isolates the corresponding one of
the four channels; it preserves the temporal spin character.

## 4. The remainder is bounded before taking the limit

The atom expansion is holomorphic in the link coordinates. The chosen
smooth gauge map is not asserted to be holomorphic in its radial or
mesh variables. The corrected proof applies Cauchy's formula only to
the analytic field atom and uses a real Taylor remainder for the
smooth substitution. Its derivatives through order eight are finite.

The support moments pay the complete spatial Taylor and periodic
quadrature remainders by

\[
               |Y|^k e^{-b|Y|}\le k!b^{-k}.
\]

Terms of engineering degree at least four therefore have a bounded
total contribution after summing the fourth power of the period.
The complete cover comparison separately bounds the winding error.
The constants displayed in equations (8)--(9) of the reviewed note
are independent of that period. In particular the asserted identity
has the form, in that note's notation,

\[
 0=-8\pi^2N c_\nu+R_N,
 \qquad |R_N|\le K_h+4K(g)N^4e^{-bN/8}.
\]

Division by the full factor \(8\pi^2N\) and the exact limit give
\(c_\nu=0\) for each of the four bulk coefficients. This step
would have failed with unrelated finite-volume coefficients; the
independently checked cover comparison supplies precisely the missing
common coefficient.

## 5. Verdict and unchanged scope

The direct Ward and large-gauge proof is accepted. Together with the
reviewed actual analytic compact output, complete scalar reference
budget, and exact finite-cutoff extraction, it supplies the classification
used by the [C13 criterion audit](c13_criterion_review.md).

The conservative local list has exactly

\[
                         1+6+40+21=68
\]

channels. Actual finite-volume winding coefficients and any differences
between finite-volume jets and their bulk limits remain in the complete
bounded remainder. The proof does not set them to zero. The orientation-
odd curvature term remains among the twenty-one gauge channels.

The smaller-period coefficient prescription remains the exact dependent-
basis construction in the full-output theorem. No large-period rank is
imposed on a smaller torus. All physical gauge fields, spinors, contacts,
source degrees and saturation coefficients remain. This review assigns
no complement, critical-trajectory, next-input, continuum or supercharge
credit.
