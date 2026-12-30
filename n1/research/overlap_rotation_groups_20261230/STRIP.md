# From real rotation coefficients to imaginary angles

## A local continuation with a common radius

The [Hankel statement](LapClaim.lean) uses a continuous Hilbert-space curve
$f$ on $[-r,r]$ with $r>0$. It requires that $⟨f(s),f(t)⟩$ there depend only
on $s+t$. It gives a holomorphic extension agreeing on $|t|<r/8$.
No derivative estimates for the curve enter the hypotheses.

1. Sample an equally spaced grid and its intermediate half steps.
   The [compressed shift](LapCompress.lean) is defined using a right
   inverse on the finite span and orthogonal projection of the shifted
   samples. Symmetry and positivity follow from the two Gram identities.
   Linear dependence is allowed. The [grid proof](LapGrid.lean) only
   iterates the operator while the next sample belongs to the span.
2. [Diagonalization](LapSpectrum.lean) yields finite sums of complex powers
   of positive eigenvalues. The [zero mode](LapPower.lean) is set to zero.
   Interpolation is asserted only at strictly positive integer positions.
   The two endpoints bound the interpolant on the vertical strip.
3. On the [factorial meshes](LapRat.lean), any finite set of rational
   interior points eventually gives common values. For differences of
   interpolants the [zeros](LapZeros.lean) give a geometric bound
   by division and the maximum principle. This gives a
   [uniform limit](LapUniform.lean) on a smaller disk. Rational density
   and continuity give [agreement with the original curve](LapEnd.lean).

## From local continuations to a group

The [curve family](VirClaim.lean) satisfies the mixed Hankel identity and
has total span at zero. [Two scalar continuations](VirPair.lean) of the
mixed pairing give preservation of the Gram matrices on a short imaginary
interval. The resulting map is well defined even on a dependent family.
Extension from the dense span, the [local law](VirLocal.lean) and opposite
parameters give unitaries. [Subdivision](VirGlobal.lean) extends the local
law to a unique homomorphism on the real line. The
[translated charts](VirStrip.lean) agree on their overlaps, which gives
the whole strip and the identity

$$F(z-it)=V(t)F(z),\qquad |\operatorname{Re}z|<r/32.$$

The [word application](TurEnd.lean) needs only the scalar conditions
[Turns](TurClaim.lean). Continuity in norm follows by expanding a squared
difference into diagonal coefficients. The [linear span](RchSpan.lean)
retains the same strip width. Unitarity gives $‖F(z)‖=‖F(\operatorname{Re}z)‖$.
The [smooth-vector generator](OsGeneratorClaim.lean) satisfies
$\frac{d}{dt}V(t)v=iV(t)Jv$ and its [power identities](OsGeneratorPowers.lean)
on that domain. The result concerns the symmetric operator there and does
not identify a self-adjoint closure.

## Spatial rotations and extension

[SpinWords](OsSpinClaim.lean) uses the spin subgroup of the actual GoT
matrix group. The finite-word form identity gives the norm isometry.
The heat and spatial translation identities extend to real spacetime by
uniqueness of the time continuation. The
[finite-shift algebra](OsFiniteApprox.lean) separates rotations via their
matrix entries. Haar averaging and uniform approximation prove
[finite-orbit density](OsFiniteEnd.lean), with the additional
representability condition in the cone case.

[Simple connectedness](OsSimpleEnd.lean) follows from
[coordinates on the matrix group](OsSLHomeo.lean) and explicit path
homotopies avoiding the zero first column. For a local product law one
uses [short increments](OsNeighborhood.lean), [path transport](OsTransport.lean)
and [homotopy invariance](OsMonodromy.lean).
[Globalization](OsGlobalEnd.lean) uses no commutativity of the target.
This argument applies once the different directions satisfy the *same*
local law. It does not infer that law from the individual strips.
