# Measuring the rotation shell with two insertions

[Main theorem](LocalBounds/ShellGap.lean#L25) · [Compact formulation](LocalBounds/ShellGap.lean#L64) · [Scalar relation](RELATION.md) · [Measurement windows](WINDOWS.md) · [Verification](REPLAY.md)

## Input at one ray

[The ray condition](LocalBounds/ShellLines.lean#L45) uses a test $h$, a field $x$ on the shell, a central field $O$ and a spectator $j$. The reading $L_n(h,x,O,j)$ has a radius index $n$. The charge acting on the point fields must move to the **same** spectator map used in the signed two-insertion Ward identity. The sign comes from the action of the spin center. Integration by parts holds eventually for each fixed test, field pair and spectator. Its threshold can depend on these arguments.

For each fixed triple $(h,x,O)$, [the Wilson condition](LocalBounds/ShellSeries.lean#L20) requires a finite list $a_i$ of fields and sequences $c_i(n)$ such that for every spectator $j$,
$$
 L_n(h,x,O,j)-\sum_i c_i(n)P_j(a_i)\longrightarrow 0 .
$$
The fields and coefficients are chosen before $j$. The limit is pointwise in $j$.

The [rotation Ward identity](LocalBounds/ShellRead.lean#L22) uses the full stress flux. For each central field and spectator its eventual value must be a common nonzero factor times the left Cartan derivative of the measured orbit. This assumption is distinct from the ordinary translation charge normalization.

## Construction

[ShellTensor](LocalBounds/ShellTensor.lean) forms the algebraic tensor product of tests and fields modulo the two integration-by-parts relations. [ShellSection](LocalBounds/ShellSection.lean) chooses representatives linearly. Changing a representative gives the same reading eventually for each fixed spectator, which permits exceptional early radii. Taking finite sums of the coefficient spaces gives the expansion on the quotient.

[ShellParity](LocalBounds/ShellParity.lean) checks the signs of the actual charge and translation operations. [ShellWard](LocalBounds/ShellWard.lean) transports the Ward identity and flux. [ShellCartan](LocalBounds/ShellCartan.lean) computes the derivative by evaluating algebraic functionals on the same finite tensor orbits. Together these yield [measuredShell](LocalBounds/ShellRead.lean#L27), [its axis identity](LocalBounds/ShellRead.lean#L60) and [rotation exactness on closed fields](LocalBounds/ShellRead.lean#L72).

[The final substitution](LocalBounds/ShellLines.lean#L101) keeps the original angular expansion, scalar equation, radial measurements and finite-part prescription. The statement remains conditional on the physical measurements, including the two Ward identities and the finite expansions above.
