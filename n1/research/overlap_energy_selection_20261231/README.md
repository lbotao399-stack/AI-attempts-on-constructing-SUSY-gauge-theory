# Vacuum energy selection from seven lattice estimates

Adjoint overlap construction, Group 4 of [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8244570966). Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Independent mathematical review requested.

## Result

[Seven](SlopeSelection/Seven.lean) retains exactly the original partition bound, scalar shift, twist bound, small boxes, coupling rate, coupling shift and energy nonnegativity at bounded deficit. Given these estimates and the original lattice and disk data, [lattice_limits](SlopeSelection/Lattice.lean) gives a **single cutoff sequence** $c$ and a **single period sequence** $q$, both chosen before the coupling. On the fixed interval

$$
J=[\mathrm{lo}+C_1,\mathrm{hi}-C_1],
\qquad |J|\ge 2C_1>0,
$$

the following hold for almost every $x$.

* For every period $i$, the original normalized vacuum, the magnetic ratio and the original energy converge along $c$. The ratio limit belongs to $(0,1]$.
* The limiting energies satisfy $e_{q(n)}(x)\to0$.
* A further subsequence of $q$ has bounded vacuum deficit. This last subsequence may depend on $x$.

[choose_lattice](SlopeSelection/Choice.lean) imposes all the original countably many full-measure conditions and returns `Energy.Choice` and `BoundsSplit.VacuumLower` on the **same** subtrajectory, using the same scalar $w$. This suffices for all four consumers below. The comparison works with bounded functions of the slopes and requires no integrability of the limiting energy itself. In particular this proof does not establish the pointwise growth estimate of Vacuum energy, Lemma 6(b), or its original mean-energy conclusion.

## Application to the two construction branches

In the namespace `SlopeSelection`, the [direct](SlopeSelection/Final.lean) and [averaged](SlopeSelection/Averaged.lean) entry points prove `LatticeGap.Final`. Compare with the original [open](../lattice_gap_open_20261230/LatticeOpen/Final.lean), [massless](../lattice_gap_open_20261230/LatticeOpen/Massless.lean) and [averaged](../lattice_gap_open_20261230/LatticeOpen/Scalar.lean) statements. [Audit.lean.in](Audit.lean.in) checks equality of the dependent types after replacing `Seven` by `Recon.ScalarEstimates`. It also checks the seven projected field types and identifies the omitted field. The full-measure hypothesis continues to use the original, larger interval.

| Entry point | Family estimates | Programme estimates | Total before | Total here | Data fields before and here |
| --- | --- | --- | --- | --- | --- |
| `final_of_massless` | 8 → 7 | 21 | 29 | 28 | 73 |
| `final_of_massless_averaged` | 8 → 7 | 21 | 29 | 28 | 72 |
| `final_of_open` | 8 → 7 | 22 | 30 | 29 | 69 |
| `final_of_open_averaged` | 8 → 7 | 22 | 30 | 29 | 68 |

The table compares the same upstream signatures before and after the selection proof. It uses the original witnesses and counts. It does not combine counts from separate presentations in #2334 and #2340. No scoring files are changed.

For the remaining work, the seven estimates need actual physical proofs. In particular the sign on bounded-deficit histories is an input. This argument does not construct the disk data, the programme, the mixed Ward estimates or the nonzero condensate. It does not identify a positive sea mass with exact zero. This is a reduction of the assumptions needed for existence, independent of the conditional continuum theorem H1.

## How to read the proof

[Proof and quantifiers](PROOF.md) gives the analytic comparison, the lattice shifts and the two limit passages. The following files are convenient places to start.

| Question | Lean source |
| --- | --- |
| How is a lower bound at one point obtained for the magnetic partition? | [Magnetic](SlopeSelection/Magnetic.lean), [Seven](SlopeSelection/Seven.lean) |
| How are nonreal zeros handled without requiring a zero-free strip? | [Residual](SlopeSelection/Residual.lean), [Poles](SlopeSelection/Poles.lean), [Lift](SlopeSelection/Lift.lean) |
| Why can one compare positive and negative *clipped* slopes? | [Penalty](SlopeSelection/Penalty.lean), [Barrier](SlopeSelection/Barrier.lean), [Inequality](SlopeSelection/Inequality.lean) |
| Where is the common endpoint chosen? | [History](SlopeSelection/History.lean), [Tail](SlopeSelection/Tail.lean), [Shift](SlopeSelection/Shift.lean) |
| Which limits and signs are used? | [Scale](SlopeSelection/Scale.lean), [Speed](SlopeSelection/Speed.lean), [Sign](SlopeSelection/Sign.lean), [Transfer](SlopeSelection/Transfer.lean) |
| Which subsequences can depend on the coupling? | [Average](SlopeSelection/Average.lean), [Common](SlopeSelection/Common.lean), [Lattice](SlopeSelection/Lattice.lean), [Vacuum](SlopeSelection/Vacuum.lean) |

## Reproduction

Run from this directory with Python 3.10 or later and the Lean 4.19.0 toolchain of [the formal project](../mass_gap_formal_20261227). Its locked Lake packages must already be built. Supply a new output directory and an absolute path to the Lean executable. Use an existing checked build for the middle input when available.

```sh
python3 -I -B inputs.py
python3 -I -B upstream.py
python3 -I -B upstream.py --lean "$LEAN" --jobs 3 --out "$INPUTS"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 --objects "$INPUTS" --out "$RUN"
```

The first two commands just check the source paths, contents and import graph. The third is the optional rebuild. The fourth admits a combined source/object tree only after a second name-and-source hash check. It exposes only pinned upstream objects in a fresh stage and compiles this packet from source. The final replay starts with an empty kernel. The verifier uses the pinned [GoT replay](../gap_of_theory_20261227/Replay.lean) with the [selector by chidafenxiaogui-alt](../lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in) from #2302, selecting this namespace and checking the transitive dependencies of the four consuming theorems separately.

[Build and replay evidence](RECEIPT.md) records which inputs were shared, the two verification stages and the scope of the checks.
