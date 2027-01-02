# Actual Gaussian ratios in the generated component integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 1 January 2027 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/702b3782637a3df336a5f9433f55a3fb6dbdff38) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5bdf20ca7c3e612dce8fd6c834c111c8be42fde4) · [Internal AI review](REVIEW.md).

[November §10.4](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), §11 and §12. The input [RatioWords](../RatioWords/README.md) supplies the physical signed factors and endpoint charges. The missing step here was substitution into [the generated receiver](../../../u04_actual_generated_component_path_rows432_20261230/OriginalActualGeneratedComponentIntegrated851.lean) including its actual Gaussian normalization and measurable signed payload.

## Checked statement

[Actual](Actual.lean) derives [RealStage](Band.lean) and [Stage](Stage.lean) for the admitted tagged rows. The small-coupling test at fixed controls uses the lower radius bound in §7.2, $g\ge c g_0$, $|\beta g^2|\le D$, $\Re\beta>0$ and $(g^2\Re\beta)^{-1}\le y$. For the physical real coupling the last three tests hold with $D=y=1$.

For an injection of the selected coordinates, write $C_I$ for the principal covariance. The comparison scale inside the original complex density is fixed by

$$
 Q=g^2 C_I^{-1},\qquad
 (\Re\beta\,Q)^{-1}=(g^2\Re\beta)^{-1}C_I\le yK\,1.
$$

[Precision](Precision.lean) and [Law](Law.lean) give the scaled inverse, real partition function and equality of the absolute real density measure at $\beta=g^{-2}$ to the inherited law. The complex comparison still pays $(|\beta|/\Re\beta)^{|I|/2}$.

* [Radial](Radial.lean), [Rows](Rows.lean), [Energy](Energy.lean) and [Mandatory](Mandatory.lean) prove measurability of the six literal physical rows, selected affine subtraction, mean square and ancillary factors from the individual observations.
* [Assignment](Assignment.lean) and [Wick](Wick.lean) use the full signed ordered read, retaining mismatches, collisions, and the simultaneous rare-event inequalities. [Payload](Payload.lean) proves measurability of the full component product.
* [Integrated](Integrated.lean) substitutes the actual Mayer terms and their prices, repeated-endpoint budget, precision, tilt $1/(4K_c)$, absolute path rows and score into `actualGeneratedFullSelectedIntegrated`. [Estimate](Estimate.lean) states the absolute integral inequality and integrability with the owner, ratio, rare and score factors uncombined.

## Scope

[Primitives](Inputs.lean) exposes the remaining observations, geometric cover, owner reserve, ancillary prices, scalar and open/pair rows and polynomial score. The component owner coefficient is independent of the comparison-band constant. The inequality retains its sign, and strict suppression requires a positive owner coefficient. There is no proof yet that the external owner and Wick inputs arise from the same admitted history. A physical choice of the component and sector radii must respect the geometric hypotheses. This is a finite component of (12.9). The differentiated regular norm, support and all-rank history sums, source replacements and tag/Haar integration remain open. No grade change.

The direct integral initially required the selected diagonal and product measurability as hypotheses. Estimating individual endpoints as independent normals would lose the required law. The present substitution keeps one joint precision. The next step is to obtain the principal law as an actual coordinate pushforward and transport the component integral.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/GeneratedRatios
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked the staged compilations with `--audit-stage` and ran the separate kernel driver with trust zero. The 1124 upstream and 17 local modules use 101 library imports. Replay counted 10165 constants, 4682 named roots including 39 local, and 47 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `0f79bef538a27f61d4cf501a7c4533d801765cea8670880a7356cb13b608a4b1`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
