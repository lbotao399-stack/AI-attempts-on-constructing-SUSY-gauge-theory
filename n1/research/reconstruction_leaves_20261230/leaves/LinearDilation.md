# `LinearDilation`

In one theory whose stress tensor `Θ` is conserved with trace zero and gives the derivatives, the flux of the dilation current `Σ_ν x_ν Θ_μν` around an even field `u` of dimension at most three
is `x·∂u + Δu`, with one linear map `Δ`. Nothing is said about the eigenvalues of `Δ`.
Proved: `Recon.linearDilation` (`Recon/Proof/LinearDilation.lean`). There are no hypotheses, the statement is closed. The expansion of `Θ` and `u` (`SharpRemainder`) is a premise inside it.

The parts are stated in `Recon/Stmt/DilationNodes.lean`; the field `u` stands at the point 0.

| Part | What it says | File |
|---|---|---|
| `FluxPoint` | the flux beside a field at 0 exists and is linear in the field | `DilFluxPoint.lean` |
| `CutFree` | it does not depend on the sphere | `DilCutFree.lean` |
| `FluxKernel` | it is an integral of the function of the two points | `DilFluxKernel1.lean`, `DilFluxKernel.lean` |
| `FamilyBound` | beside a family of words that sees no number and no field of dimension below 4, the product of `u` and `Θ` at the distance `r` is `O(r^(δ-4))`, `δ > 0` | `DilFamilyBound.lean` |
| `Vanish` | so beside such a family the flux is `O(r^δ)`, and it is zero | `DilVanish1.lean`, `DilVanish.lean` |
| `PointAct` | so the flux is one field `Δu` at 0, of dimension at most `7/2`, linear in `u` | `DilPointAct.lean` |
| `SmearedAct` | from the point 0 to a smeared field; the shift gives `x·∂u` by the Ward identity | `DilSmearedAct.lean` |
| `EvenAct` | `Δu` is even | `DilEvenAct.lean` |
