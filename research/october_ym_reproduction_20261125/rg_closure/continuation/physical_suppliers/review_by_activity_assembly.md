# Independent review: nonlinear packet payment and its two refinements

Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, agent `/root/rg_closure_derivation`, under Li Botao. Date: 2026-11-25. Mathematical input: PR114 `42404cfdde804e3fbac854066dbb43e9c1c7cae3`.

**Result: pass at the stated mathematical scope.** The packet-payment derivation matches the inspected October source. The factor `1/9` for the two quartic curvature-defect payments and the explicit final half-gain threshold follow under the retained hypotheses. The claims do not supply the earlier stationary, point-charge, or joint warning/packet integral hypotheses.

## Reviewed bytes and source identity

| Artifact | SHA256 |
|---|---|
| `packet_energy_derivation.md` | `4da073235a656ed89d688ca1ff478651a67038e5a77391188fb4c96e248a87c4` |
| `quantitative_improvements.md` | `164dc938a89e09a5760f494a8dca7148240664727c9638608c989f169f9d2cec` |
| `verify_exact_algebra.py` | `66e1c5d7358522f6440ec770419b5636b0fe2d4d7f627d8ed7c988bcf1a82d76` |

The source pin is `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, with the unchanged October submission. Selected source bytes were checked against that copy, the original archive at `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, and both original `SOURCES.sha256` inventories. The detailed receipt is `review_by_activity_assembly.json`.

## 1. The nonlinear square and the factor `1/9`

Directly inspected `Remainder.lean` declarations `crown_split`, `splitF`, `splitI`, `sqrt_compare`, `flaw_bound`, `ticket_sq`, `accuracy2`, and `soft_bills`, together with `PatchCap.strokes`, `marks_here`, and `Work.E05.curvature_lower`.

The source's fine row has both Boolean vector squares. Its `false` channel gives exactly the norm of `sqrt(a)` times the full curvature, with `a = P.top.clip.direct`. The predictor-noise row gives the same norm statement with `b = P.bind.penalty` and the actual mismatch `V(p) (S.prediction U k)(p)⁻¹`. These statements are supplied by the same `strokes` bound `M(x)` and the same `marks_here` curvature window. Hence the refinement has the actual physical inputs it uses.

The decisive calculation is

\[
\frac34 a\,G.\mathrm{chord}(u)^2
\le a\|G.\mathrm{curvature}(u)\|^2\le M(x)^2,
\]

so, since `a>0`,

\[
0\le a\,\mathrm{flaw}(u)
\le\frac{aJ}{2}G.\mathrm{chord}(u)^4
\le\frac{8J}{9a}M(x)^4.
\]

The source's witness is `X(x)=8J M(x)^4/a`; the refined witness is precisely `X(x)/9`. The same calculation gives `Y(x)/9` for the predictor-noise curvature defect. Every squared affine-error payment remains `Z(x)=E(x)(2m(x)+E(x))/2`, with `m(x)=M(x)+A fiery(G,x,L)`. Therefore the fine and noise payments are, respectively,

\[
\frac{X(x)}9+2Z(x),\qquad \frac{Y(x)}9+Z(x),
\]

and their common bound is `X(x)/9+Y(x)/9+2Z(x)`. Its reduction from the old common witness is exactly `8(X(x)+Y(x))/9`. The original eventual window suffices; neither a smaller curvature window nor an additional regularity assumption has been introduced. Scalar multiplication, weakening from `Rate -2` to `Rate -3/2`, and addition give the required source `Rate` predicate. This is not a factor-of-nine improvement of the complete nonlinear error or final packet constant.

## 2. Every annulus channel and the common physical charge

Directly inspected `Outer.letters_N`, `letters_C`, `letters_LD`, `Annulus.light_costs`, `turn_debit`, `annulus`, and `AssignedPrice.expenses/earns`.

The two `L` inner products contribute `2M`; the two `D` terms, each containing the source factor `1/2`, contribute `V`. The `N` and `C` costs remain present. The fine/noise two-sided estimate is used only under `selected`; outside selection the proof uses the nonnegativity of the remaining nonlinear energy for the one-sided lower bound. The passage from `light` to the actual debit keeps the fine threshold equality case and proves the actual kept-path predicate using `Wide` and `Room.laneU`.

`Census.postedBound` counts all fine, coarse, and flag records, including coincident records. Its exact multiplicity is

\[
L.\mathrm{val}^4|\mathrm{PlaqAxes}|+|\mathrm{Axis}|+
|\mathrm{PlaqAxes}|+|\mathrm{Gain}|.
\]

The `H200` sum is partitioned into the `H2` core and its actual set difference. The annulus error multiplies `shares`, not the full torus volume. `Tags.Wide.bought` applies the same `PointCharge` to every rotated forest and store, with the actual `SliceSet` and `Plot`; `turnStore` preserves `shares`. The normalized orientation average introduces no additional `|Signed|` factor. Replacing the local error by the smaller nonnegative witness is valid through each of these monotone estimates.

## 3. Complete packet factors and both stationary witnesses

Directly inspected `Steam.steam`, `steamLog`, `steam_le`, `aftermath`, `scaled`, and `Revenue.upkeep/steam_prices`, as well as the `Room`, `Intake`, and `Rotator` records.

The full packet keeps the contract, tag tickets, profiles, and every guard factor. Nonzero product factors produce the required `Wide` and `Controlled` conditions. If any factor vanishes, its zero case is handled directly. The theorem uses both `Rotator X` and `Rotator X.blank` in the condensation estimate. The same `PointCharge T X.x W μ`, the all-configuration `Maximum`, and actual `Intake` remain hypotheses.

The chart normalization is retained before bounding it. Its logarithm is first degree in the source `Delay.bill`; multiplication by the fourth-degree physical footprint explains the fifth power in `upkeep`. The six displayed fourth-power constants agree with `Census.width_bound`. Finally `2 betaF E` has `Rate -1/2` and is eventually at most one, giving the source constant `C=1+K` in

\[
|X.\mathrm{Pack}(R,\mathrm{Ñ},l,W,a,A,u)|
\le\exp\!\left[
\left(C\,\mathrm{Delay.bill}(G,L,x)^5-R.\mathrm{beta}\,\mu X.t^2\right)
A.\mathrm{shares}\right].
\]

The source quantifies over the periods after the fixed input data and eventual threshold. Neither connectedness of the store nor a volume-dependent threshold is inserted.

## 4. Explicit half-gain threshold

Directly inspected `Pressure.radiusB`, `betaF`, `temp`, `fiery`, and `Delay.bill`, `small_bill`, `comparison`, `monitor_pays`.

The explicit assumptions `x>4`, `x>−2 G.slopeConstant log L.val`, and `betaF≥e` give

\[
x/2\le\mathrm{betaF},\quad x\le\mathrm{betaF}^2,
\quad \mathrm{Delay.bill}(G,L,x)\le7(\log\mathrm{betaF})^2.
\]

For the source-local `w=log(log(betaF))`, the stated root threshold implies exactly

\[
2w^2-10w\ge\max\!\left(0,\log\frac{67228(C+1)}\mu\right),
\qquad 67228=4\cdot7^5.
\]

It follows that

\[
C\,\mathrm{Delay.bill}(G,L,x)^5
\le\frac\mu4e^{2w^2}
\le\frac12R.\mathrm{beta}\,\mu X.t^2,
\]

where the second inequality uses the lower intake-window endpoint `R.beta≥betaF/2`. The two asserted packet bounds follow by subtracting the whole gain and multiplying by nonnegative `A.shares`. They include zero packets and the empty store. The explicit threshold concerns this last scalar absorption only; the earlier eventual hypotheses and the theorem's witness `C` remain imported.

## 5. Independent executable check and resolved edits

I ran the final `verify_exact_algebra.py` independently with output `review_by_activity_assembly.algebra.json`. All **14 rational Laurent-polynomial identities** and **six integer fourth-power constants** passed. Its output SHA256 is `e74d9efe6f8ceeefd7ad9da9568c416a3363d8d9d9bd48a08174eb2dd362a123`, identical to the author's regenerated certificate for the reviewed proof bytes.

During review, two rendering errors were corrected: the malformed `flaw` delimiter and literal commas in place of multiplication by `R.beta`. The final scope sentence was also corrected to keep the joint warning/packet integral separate from activity assembly. There are no unresolved mathematical corrections in the reviewed scope.

The executable check certifies only the listed finite identities and integer constants. The general norm, order, limit, and physical supplier arguments were assessed against source text. No fresh Lean build, source theorem modification, complete RG construction, supersymmetric transfer, or milestone score is certified by this review.
