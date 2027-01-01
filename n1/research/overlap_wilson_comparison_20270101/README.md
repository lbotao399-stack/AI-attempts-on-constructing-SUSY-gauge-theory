# A forward shift comparison for the physical index

This packet addresses the small-plaquette route to the charge rule in [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8268280925). It extends the [spin comparison](../overlap_index_transport_20270101/) to changes of the four transport matrices. The input configuration, the scalar weight and the integer index are the original ones.

For an admissible configuration, choose any four circular seam phases. Let $W$ be its Wilson frame. Let $V$ be any Wilson frame with the six forward commutators bounded by $1/48$. A unitary $M$ from the original slots to the new slots must intertwine the four spin matrices and chirality. Assume only the following forward error bound on transport.

$$
\sum_{\mu=0}^3\|V.T_\mu M-M W.T_\mu\|_{\rm op}\le \tfrac12.
$$

[WilsonCompare.physical](WilsonCompare/Physical.lean) gives $-\operatorname{tr}\operatorname{sign}(V.H)/2$ equal to the original integer index. In the same file, `divided` identifies four-divisibility with the corresponding test on $V.H$. The matrix types on the two sides can differ. Unitarity of $M$ still requires equal dimensions.

| Entry | Scope |
| --- | --- |
| [Distance](WilsonCompare/Distance.lean) | Exact adjoint chord polynomial and a two-link Lipschitz bound with constant $2$. |
| [Admitted](WilsonCompare/Admitted.lean) | Forward commutators at most $1/60$ on the support of the original gauge density, hence the $1/48$ hypotheses also hold for all circular seam phases. |
| [Increment](WilsonCompare/Increment.lean) | For one direction and any matrix intertwining its spin, the Wilson increment error and the shift error have exactly the same operator norm. |
| [Comparison](WilsonCompare/Comparison.lean) | Compare two tight frames on possibly different carriers, or take $M=1$ on one carrier. |
| [Wilson](WilsonCompare/Wilson.lean) | The same result with just the Hamiltonian error and a unitary identification. |
| [Intertwine](WilsonCompare/Intertwine.lean) | The original sign series respects exact intertwining by arbitrary rectangular maps. |
| [Reserve](WilsonCompare/Reserve.lean) | Positive parts may have norm $48$. The square error on the segment is at most $11/16$. |

See the [proof](PROOF.md) and [verification](RECEIPT.md). This supplies a stability step. A change of dimension still needs an additive argument. One must also construct the refined links and the comparison with four copies, prove the resulting divisibility and match the fitted generators. The estimate counts remain 24 and 25. No score change.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2805 instructions](../overlap_index_transport_20270101/README.md#reproduction). Keep all its absolute input directories and set `$SPIN` to its first verified output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" \
  --character "$CHARACTER" --finite "$FINITE" \
  --index "$INDEX" --spin "$SPIN" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
