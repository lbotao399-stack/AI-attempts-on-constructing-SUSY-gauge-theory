# The rooted predictor and the comparison with the flat rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a353c93a1763effdb43612c668f96c51f555aa75) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/41564930c83b29037116d22f0157da55a119a814) · [Internal AI review](REVIEW.md).

[November §§7.1, 8.7 and 10.4.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Physical windows](../PhysicalWindows/README.md) · [Ordered pair inputs](Orders.lean) · [Native comparison](Native.lean).

## The two endpoint variations

Let $p_0$ count the sites in a frame patch. The [objective](Objective.lean) uses the uniform pair average of $1-\tfrac12\operatorname{Re}\operatorname{tr}$ on the dressed order-averaged transports. The [color functional](Color.lean) is $-\tfrac12\operatorname{Re}\operatorname{tr}$ after left multiplication by the corresponding original color matrix. The two contributions from a variation of the frame at a site coincide since the reversed dressed transport is the adjoint and the color functional changes sign. [Stationarity](Stationary.lean) therefore sets each row sum of the color components to zero.

In the [rooted equation](Frame.lean) subtract the root row, divide by $p_0$, then add the root angle. The angle derivative at the flat input is the identity. For a pair variation $M$ and a root $r$, the [frame-angle derivative](Root.lean) at $x$ in component $i$ is

$$
-\frac{1}{p_0}
\sum_{\substack{y\in D\\\mathrm{patch\ sites}}}
\bigl(\mathrm{coord}_i(M_{xy})-\mathrm{coord}_i(M_{ry})\bigr).
$$

Here $D$ is the patch and $\mathrm{coord}_i$ is the color functional above. [Attainment](Attain.lean), [flat uniqueness](Strict.lean), [concentration](Cluster.lean) and the [inverse chart](Solve.lean) put all sufficiently weak paired rooted minimizers on that branch.

## The connector and rows

For the [weighted connector matrix](Samples.lean) $M$ with $\tfrac12\operatorname{Re}\operatorname{tr}(MM^*)>0$, [nearest projection](Nearest.lean) and the [right derivative](Row.lean) give

$$
Q=\frac{M}{\sqrt{\tfrac12\operatorname{Re}\operatorname{tr}(MM^*)}},\qquad
\mathrm{coord}_i(\dot Q Q^*)=
\frac{\mathrm{coord}_i(\dot M M^*)}{\tfrac12\operatorname{Re}\operatorname{tr}(MM^*)}.
$$

The radial derivative has zero color projection. [Signed letters](Letters.lean), [gauge rotation](RotatedLine.lean) and [all visits](Telescoping.lean) preserve noncommuting order and repeated reads. At fixed length ceiling $N$ and weak-link error $\delta$, [Size](Size.lean) and [Scale](Scale.lean) bound the input error and the marked tangent error by $N\,\mathrm{unitCost}^N\,\mathrm{flipCost}\,\delta$ and the resulting row error by $\mathrm{c}(i)\delta$.

[Tile](Tile.lean) supplies the flat comparison for the common fine parent and separate signed noise rows. [Native](Native.lean) uses a supplied weak gauge, inactive lifted paths, minimizing branch on the protected germ, supporting roster, central identifications, amplitudes and numerical budgets. Raw row prices and derivatives, frozen derivatives and moving links are inputs. This proves a fixed-template comparison. Physical branch decisions and the all-depth induction remain outside this proof. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) verifies original Git blobs before applying the two specified Lean 4.32 compatibility edits to `FlatPatchGap` and `AxialWitnessGenerator`. It checks a separate digest over the compiled versions. Use an absent directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PatchGap
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and empty-stage trust-zero replay agreed on 702 frozen and 74 local modules, 7,584 constants and 3,252 named roots including 354 local. Both skipped 40 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `5776819a3ddcb3bfd5345fb81440bad26dd3403598249b1adbba34425031a6f7`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
