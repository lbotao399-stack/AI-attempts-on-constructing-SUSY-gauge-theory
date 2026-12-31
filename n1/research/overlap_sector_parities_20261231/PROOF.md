# From a finite parity space to zero charge

## Translations

If the orbit of a vector lies in a finite-dimensional subspace,
take a sequence along a spatial ray. All translates have the
same norm, so a subsequence converges in norm. The weak limit
is the projection onto the translation-invariant vectors.
The distance to that projection is constant along the orbit
and tends to zero on the subsequence. Thus [the original vector
is invariant](PsdOrbit.lean). The spin element `−1` commutes
with translations, so this applies to [either finite
eigenspace](PsdEnd.lean).

## Spin and charge

Covariance [reverses the sign](PsnFlip.lean) of the spin
eigenvalue when a supercharge acts. Suppose one of the eigenspaces
has finite dimension. On its smooth vectors the charges vanish
by translation invariance. On a smooth vector in the other
eigenspace, the image under a charge lies in the finite one.
The adjoint charge therefore kills the image. Pairing with the
original vector gives [zero squared norm](PsnVanish.lean).
Adding the two parity components and using the adjoint relation
again gives [vanishing of all charges](PsnEnd.lean).

## Nonvanishing in the sectors

If `Q 0` vanishes then its graded commutator with every smeared
field vanishes. Field injectivity kills the corresponding
variations of labels. In particular `δ 0 (lam 1)` vanishes, contrary
to `F ≠ 0`. The [nonzero source](PsfSource.lean) comes from the
current multiplet. In a decomposition we intersect the full
measure sets of field injectivity and the operator laws.
The argument works for each given decomposition and imposes no
uniform exceptional set across decompositions.
