# The finite reflected integral

The links, Wilson matrix, measure and spin basis are the pinned
[finite SU(2) definitions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean).
The sign on wrapping any one of the four spin axes is negative.
Throughout, $n$ is even and at least four. The conventions come from
[Gram plane](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md)
and the [paired Wilson calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/mass_gap_u05_twisted_vacuum_20261230/fermions.md).

## Observable and endcaps

Use $J=\operatorname{diag}(i\sigma_2,i\sigma_2)$,
$\Gamma=\operatorname{diag}(1,1,-1,-1)$, $C=-J\Gamma$ and
$P_\pm=(1\pm\Gamma)/2$. Operators are in the original field order.
The two choices of [field](Column.lean) are

$$
    F=i(a+Ja^\dagger), \qquad
    X=i(P_-a+P_+Ja^\dagger).
$$

Either choice is used consistently for the whole [experiment](Experiment.lean).
A row contracts linearly with the field. A term consists of a link
coefficient and a list of such rows. There is no restriction on the
length or parity, and a finite sum may mix lengths. [`Supported`](Majorana.lean)
asks that coefficients be bounded, measurable and depend on interior
links, with the gauge law for the summed observable. Individual terms
can transform into each other. For the application to smeared physical
words these facts are [proved here](fields.md).

Write $\Omega$ for the state filled in spins 0 and 1, and
$\mathcal P$ for the all-pairs state on the empty state. Put
$Q(H)=\sum_{ij}H_{ij}a^\dagger_i a_j$ and sum
$B=a^\dagger_0 a^\dagger_1-a_2a_3$ over sites and colors.
The [entry](Prepared.lean) is

$$
 \int w_\beta(U)
   \langle\Omega|(\Theta O_i)(U) O_j(U)
       e^{m B} e^{u Q(H_W(U))}\mathcal P\rangle\,dU.
$$

The product order is important. `prepared_eq` applies the oriented
empty-product identity of the pinned vacuum proof. It allows this
entry to be read in the filled representation. [`change_basis`](Reading.lean)
uses the common filled vacuum relations to change that representation
without changing an entry. The parameters are $\beta,u\ge0$ and $m$
real. The positivity conclusion concerns the numerator itself.
[Division by the auxiliary vacuum](Experiment.lean) is also allowed
when that vacuum is nonzero. There is no division at individual links.

## Reflection and the half-period move

In the first chart the positive half has lattice coordinate
$0,\ldots,n/2-1$ along $a$. The reflected coordinate is $n-1-x_a$.
Conjugate the link coefficient and the row, reflect links with the
normal link orientation reversed, and reverse the order of the rows.
The spin matrix in this chart is [**$-C\gamma_a$**](MatrixS.lean).
For a row length $d$ the phase from $i$ and reversal is
$i^d(-1)^{d(d-1)/2}$, equal to $1$ or $i$ according to parity.
[`reverse_phase`](Reverse.lean) uses just anticommutation, so it
includes repeated slots. The [parity operator](Parity.lean) in the
two half spaces implements the sign for crossing the other half.
Dropping it gives a wrong odd-word reading.

The continuum positive half corresponds to the *upper* lattice half.
[Roll](Roll.lean) moves the origin by half a period and transports
the antiperiodic signs of the fields as well as the links.
[`downRow`](HighSpin.lean) has **$+C\gamma_a$** there.
Changing only the reflected spin sign gives a different answer.
[`high_eq`](HighPlane.lean) proves equality of the two integrals,
including the transformation of the coefficient functions.

## Positivity

1. [`glued`](GlueHeat.lean) writes the integrand on a pasted pair
   of half configurations as a left and right multiplication of
   the same middle heat kernel. Each end factor contains the
   observable followed by the mass insertion. The crossing terms
   of the Wilson generator are the paired scattering operators of
   the [vacuum proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/mass_gap_u05_twisted_vacuum_20261230/README.md).
   Their coefficient for the all-antiperiodic law has positive sign.
2. [`gram`](Gram.lean) and [`sample_gram`](Density.lean) give the
   finite Gram tests including both boundary plaquette factors.
   This is a statement about a kernel on pairs of halves. The
   individual integrand at arbitrary links can be complex.
3. The [integrated inequality](Measured.lean) uses the gauge law to
   eliminate the choice of boundary frame and averages using the
   independent link law. [`nonnegative`](Plane.lean) gives the real
   nonnegative quadratic value. Finite linear combinations and
   [polarization](Semidefinite.lean) give `Experiment.psd`
   in Mathlib's `Matrix.PosSemidef` convention.

## Odd words

For a site and spin choose the three unit color rows, in order.
[`triple_supported`](Baryon.lean) uses determinant one of the actual
adjoint transformation. [`triple_nonzero`](Nonzero.lean) peels off
the three factors with dual letters whose mixed anticommutators are
Kronecker deltas. Its conclusion is nonvanishing of the operator in
every filled representation, for both choices of field. A strictly
positive continuum norm for this word would need more information.

[Small CAR check](check_words.py) compares three computations at
two sites and one color, with complex combinations of different
degrees. It computes the exterior evolution from minors, transports
it by the signed permutation and separately exponentiates the
left and right generator. The finite test covers all four directions.
The full color, link integral and arbitrary box statements are in Lean.
