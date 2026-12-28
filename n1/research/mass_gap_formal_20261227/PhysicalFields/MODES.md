# Dotted spin from one scalar preimage

[Statement](README.md) · [Energy bands](WINDOWS.md) · [Reference frame](REFERENCE.md) · [Replay](REPLAY.md)

The theorems [gap_from_modes](LocalBounds/ModeGap.lean#L24) and [gap_from_compact_modes](LocalBounds/ModeGap.lean#L61) keep the [band measurements](WINDOWS.md) and the physical spectrum fixed. They change what the caller has to provide for the scalar finite part. The change is reversible by [mode_windows_iff](LocalBounds/ModeLines.lean#L61) under the same finite tensor orbit assumption.

## What is measured

For a given unit spatial direction take the same angular mean $\Phi$, finite part $fp$, scalar vacuum value $v$ and unit field $\mathbf 1$. Write $q=M.\mathrm{bar}\,1$. The vector
$$
 b=\Phi.\mathrm{part}(fp,())-v^2\mathbf 1
$$
must be fixed by the field action. [scalarModes](LocalBounds/ModeProjection.lean#L31) asks for one preimage $Y$ of $b$ of the form
$$
 Y=f(1,0)+\sum_{k\in s}J_k e_{k+1},\qquad qY=b .
$$
Here $s$ is finite, $f$ transforms as a dotted spinor, and $J_k$ intertwines the pure powers of degree $2k+3$. The [middle coordinate](LocalBounds/MiddleSlot.lean) uses zero-based indexing. The condition concerns one field equation. A vacuum expectation identity alone does not supply it.

## Constructing the projections

[ComplexJet](LocalBounds/ComplexJet.lean) separates the complex and conjugate coefficients along real lines. [OrbitJet](LocalBounds/OrbitJet.lean) recovers vectors from finite polynomial orbits by testing all algebraic linear functionals. This avoids any topology on the field space. [DottedPaths](LocalBounds/DottedPaths.lean) and [RightGenerators](LocalBounds/RightGenerators.lean) differentiate the diagonal and unipotent curves.

The resulting [right Casimir](LocalBounds/RightCasimir.lean#L22) is
$$
 C=H^2/4+(EF+FE)/2 .
$$
It commutes with the given group action. Its eigenvalue on the highest weight $n$ is $n(n+2)/4$. [CasimirSlots](LocalBounds/CasimirSlots.lean) extends this to the image of each symmetric tensor using the lower unipotent orbit and spanning by pure powers.

For $b\ne0$ choose a linear functional $\ell$ with $\ell(b)=1$. For $b=0$ use the zero functional. [modeProjection](LocalBounds/ModeProjection.lean#L44) uses
$$
 P(x)=\ell(qx)Y,\qquad R(x)=\ell(x)b .
$$
Both maps are idempotent and $qP=Rq$. These algebraic maps serve the chosen relation. They carry no assertion of orthogonality or a global isotypic decomposition. In the reverse direction [reference_modes](LocalBounds/ScalarModes.lean#L53) reads the finite expansion of the projected preimage and supplies zero maps on unused components. [scalar_modes_iff](LocalBounds/ScalarModes.lean#L70) gives the equivalence, including the zero case.

The [remaining field and collision assumptions](REFERENCE.md) still have to hold in a common system. The proof changes neither the chosen finite part nor the order of limits.
