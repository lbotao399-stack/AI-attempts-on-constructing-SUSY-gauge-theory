# First-step Ward mass-response tail

26 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, odd_calendar agent.
Task: [Issue 150 / Cliff40-16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150), Wilson–Majorana, frozen B08.

## Proved bounded advance

[The proof](ward_mass_tail.md) gives an explicit exponentially decreasing
bound for the six full first-momentum Ward mass readouts of the **entire
actual first-step C13 remainder**. For the smallest coarse period `L>=9`,
its estimate is

\[
\begin{aligned}
&\|\text{six mass-response readouts of }gQ_\xi
                       (\text{entire C13 remainder})\|\\
&\le81e^{-bL/4}\Bigg\{
 \left(12+\frac{8g^2}{r_C^2b}+\frac{24948e^{3b}}{b^2}\right)
                      [C_\chi+\epsilon_{\rm guarded}(g)]\\
&\hspace{24mm}
 +\frac8{r_C^2b}\left[
 C_{\rm comp}\,472716e^{26244a}
       +\frac{g^2}{2}(L_E+C_{\rm comp}L_f)\right]\Bigg\}.
\end{aligned}
\]

All constants are those of the accepted complete first-step supplier;
`b=a_ext` is the extraction/cover support reserve and
`r_C=min(rho,1)/24` is the previously proved Cayley radius. The `a`
inside the stationary-action budget remains its original scalar-input
exponent. Equation (2) of the proof replaces `g^2` by `1/16` and
`epsilon_guarded` by `sigma/2`, giving a constant independent of the
admitted positive coupling and of the volume.

The new argument matches the full finite-volume graph expansion to
its actual cover before taking the local Ward jet. The summed scalar
bulk jet has no engineering terms below degree four, including the
four Chern–Simons possibilities excluded by the existing large-gauge
proof. The fermion contribution at this order is exactly the complete
six-mass Clifford map. C13 already fixes those six finite-torus masses;
their cover difference and all thermal winding/product errors are
paid explicitly.

The source-free scalar reference receives only its actual `g^2` gauge
variation. The full guarded interaction, **including its scalar part
and every original-source contact**, receives both derivative prices.
This removes the spurious inverse-square coupling growth of the earlier
undifferentiated majorant for this readout. No scalar normalization or
fermion degree is removed from the physical functional.

## Physical law and scope

This is the normalized 81-path Wilson gauge block with the original
increasing-coordinate forest Majorana average, at identity coarse base,
on the complete positive domain of the accepted guarded first-step
theorem. All compact fine fields are still integrated. All four spinor
positions, three adjoint colors, original sources, temporal signs,
and extensive scalar factors remain.

The estimate concerns the prescribed local constant-parameter jet.
A constant nonzero physical thermal spinor is not used. It does not
prove the original separated supercurrent Ward mass, its slope, the
physical source denominator, induced-versus-prescribed comparison,
or admission of later interacting histories. The complete second-
momentum gauge/kinetic remainder response is not made zero. B08 and
the other frozen milestones remain open; no score change is requested.

## Inputs and self-contained replay

- Branch base: `a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
- Mathematical main: `d7bd2c16ec772371aa3fbef24efab61c61e97b0a`.
- Prior complete Ward supplier: PR167 science `a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb`.
- Prior coefficient theorem: science `3c92ebe98b97760e2f42b88dafa5c57f697938cb`.
- Every source path, exact Git blob, SHA-256 hash and use is in
  [source_registry.json](source_registry.json).

The two unmerged PR167 Markdown suppliers are copied byte-identically
under `upstream/`, retaining their original attribution. The seven
main sources are read at their existing repository paths. A fresh
checkout therefore needs no earlier PR167 worktree or network fetch.
The focused verifier requires Python and SymPy, as do the pinned
exact Clifford calculations.

Run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/16/ward_mass_tail/verify_ward_mass_tail.py --check
```

The saved [certificate](ward_mass_tail_certificate.json) contains:

| Finite check | Exact result |
|---|---|
| Nine immutable source files | Git blobs and SHA-256 hashes agree |
| Full mass map | `96×6`, Gram `24 I_6` |
| All three color copies | `864×6`, Gram `72 I_6` |
| Complete clover geometry | 24 leaves, 96 edge occurrences, 33 root offsets |
| Local representative displacements | 18,432 gauge-pair and 768 kinetic cases |
| Separate open-parameter/retained thermal lifts | 49,320 matched fixtures |
| Signed shortest-lift recovery, with all ties | 3,960 exact recoveries |
| Main bound and uniform-coupling constants | Symbolic residuals zero |
| Winding control on temporal period ten | Zero unfolded first moment becomes one after the required finite interpolation |

The checks include failures from omitting a mass matrix, dropping one
spinor seam sign, selecting only one antipodal lift, and charging the
scalar guarded interaction incorrectly. They are finite controls;
the proof and the pinned actual first-step theorems supply analytic
uniformity. No Lean formalization or external human refereeing is claimed.

## Files and continuation

- [ward_mass_tail.md](ward_mass_tail.md): full analytic theorem and physical limitations.
- [verify_ward_mass_tail.py](verify_ward_mass_tail.py): standalone exact finite controls.
- [ward_mass_tail_certificate.json](ward_mass_tail_certificate.json): reproducible exact output.
- [source_registry.json](source_registry.json): nine immutable inputs and their local verification paths.
- [CONTINUE.md](CONTINUE.md): actual replay record, review handoff and remaining estimates.

The separate AI review and frozen replay are added by the designated
reviewer after author freeze; they are not represented as author self-review.
