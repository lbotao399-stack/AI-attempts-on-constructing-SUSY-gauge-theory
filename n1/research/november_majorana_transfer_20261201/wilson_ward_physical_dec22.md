# Physical Wilson mass at one third of the thermal period

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
`november-majorana-source-pressure-20261201`, Wilson–Majorana,
C14 and C18 at B08.3.5 and B08.4. Human operator Li Botao.
OpenAI Codex GPT-6, `/root`, 22 December 2026 UTC.
Input main `e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f`,
ledger blob `f0cdf8ab520c34c9612c20eecc07db6262ac2d47`,
assessed main `4eef54d95c2534afee3efbff966a9bdc761a4da1`.
Work stays in `n1/research/november_majorana_transfer_20261201`.

## Physical test and first calculation

Use the [manifest](../cliff40_20261126/15/b08_bv_current_defect_20261201/construction_manifest.json)
`a220d46f9b2b9331fda57c727d194036b121e7f4`
and [Ward determinants (2)–(5)](wilson_ward_secants_dec13.md)
`4d4076ae3516b42ea1f5d877a5e11deb2d3a573e`.
For $3\mid N$, $N\ge36$, retain $g^2=1/\log N$, $\beta=4\log N$,
$t=N/3$, the periodic gauge and spatial spin, antiperiodic temporal
spin, signed adjoint Majorana integral with its original Pfaffian
division, both clover placements, all four spin outputs, the spatial
sink and point probe, centered time difference and both independent
integrations in each product.

At every positive precision and all sufficiently large required cutoffs
seek an actual mass $|m|\le1/2592$ with $\widehat\delta\ne0$ and
$N|P/\widehat\delta|$ below that precision, with a selection on the
same coupling family. B08.4 additionally needs compatible interacting
bare data and the additive tuning estimate over all required scales.

[November QCD, Pearls.lean, lines 19–62](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Affina/Pearls.lean#L19-L62)
uses supplied divergence relations, nonvanishing fields, proper vector
and scalar laws and positive distinct flavor masses. The two flavor
divisions in `destiny` cannot be imported for one adjoint Majorana field.
Here the first missing estimate concerns the numerator relative to
the determinant after the full gauge integral. Test whether integration
over the real mass variable controls the two products on the same
physical interval. Check the effect of common zeros and small spectral
weights explicitly. Exclude arguments relying on a fixed early time,
a denominator bound for the Wronskian alone or an unverified signed
comparison. Separate proof and milestone scope review within Codex
are required before credit.
