# Why zero-integral tests suffice for a centered label

## Recover the one-field vector

The [diagonal identity](VfvDiag.lean) identifies the reflected value
with the squared norm of an actual vacuum vector. Its vanishing kills
the vector, hence every scalar matrix element of its integral.
Subtracting an appropriate multiple of a test with nonzero integral
reduces an arbitrary compact test to one of integral zero.
[The distribution argument](VfpEnd.lean) then says that the scalar
function is constant in the window. The compact tests here may be
complex.

Pair any two positive-time points in a [common window](VfvFlat.lean).
The one-field vector is constant throughout the positive half-space.
Translating forward in imaginary time applies the
[heat operator](VfvVacuum.lean). The [large-time
limit](VfvEnd.lean) lies on the unique vacuum line with coefficient
equal to the one-point function. Centering makes this coefficient
zero. Zero-integral probes by themselves cannot rule out a constant
vacuum contribution.

## Pass from a vector to the full null relation

[Translate the midpoint](VfnPair.lean) of a strictly ordered pair
to time zero. The two-point function with the adjoint label first
is the pairing of the zero vector with an arbitrary one-field vector.
To apply the original pair-null lemma we also need the reverse
ordering. [Rotate the time direction](VfoTurn.lean) and use
[uniqueness on an open overlap](VfoOpen.lean) in the ordered tube.
[Central inversion](VfoReverse.lean) now handles the reversed times.
Continuity at distinct equal-time points gives the
[remaining case](VfoEnd.lean). Nothing is asserted on the coincidence
diagonal. Finally the double adjoint returns the original label
modulo the null space, by reflection and the kernel of `read`.

## Count the tests

Start with the full label space at the given level. As long as the
current intersection of test kernels misses a constraint, intersect
with a kernel that lowers its dimension. Every intersection contains
the kernel of `read ∘ J`. The [dimension descent](VfsRank.lean)
therefore takes at most the rank of that map many steps. In rank
zero the empty family is allowed. [Repackaging](VfsSelect.lean)
the profiles into a common window leaves the tests unchanged.
[The summed form](VfsForm.lean) is a sum of squared norms. Its
vanishing forces each term to vanish, which is the step needed for
the original `Counts` predicate.
