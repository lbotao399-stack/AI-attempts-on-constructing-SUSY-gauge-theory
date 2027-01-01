# Which couplings and which vacua survive the construction?

The four statements in [#2844](../overlap_native_stages_20270101/) imply more than the existence of a limit. They give a measurable set of couplings with a quantitative lower bound on its length. At each such coupling they give a programme on the original geometry and bare coupling. The zero-mass branches keep the mass exactly zero. They imply the original [`FinalMassless`](../lattice_gap_statement_20261229/LatticeGap/Final.lean), with the same inputs as the corresponding proofs of `Final`. All these implications are conditional.

## Entry points

In namespace `SelectedVacua`, the following four proofs return [`Covered`](SelectedVacua/Range.lean). Each conclusion can be used before invoking any mass gap theorem.

| Mass | Scalar | Construction | Gap application |
| --- | --- | --- | --- |
| Exact zero | Direct | [`covered_of_massless_stages`](SelectedVacua/Massless.lean) | [`final_massless_of_stages`](SelectedVacua/Exact.lean) |
| Exact zero | Averaged | [`covered_of_massless_averaged_stages`](SelectedVacua/MasslessAverage.lean) | [`final_massless_of_averaged_stages`](SelectedVacua/ExactAverage.lean) |
| Residual allowed | Direct | [`covered_of_open_stages`](SelectedVacua/Open.lean) | [`Covered.final`](SelectedVacua/Final.lean) |
| Residual allowed | Averaged | [`covered_of_open_averaged_stages`](SelectedVacua/OpenAverage.lean) | [`Covered.final`](SelectedVacua/Final.lean) |

The [comparison of types](Audit.lean.in) checks the input lists and the mass tag for all four statements. [`Covered.existence`](SelectedVacua/Range.lean) forgets the additional information and recovers `LatticeGap.Existence`. [`Constructed.good`](SelectedVacua/Final.lean) applies the conditional gap theorem to the very same fields in almost every vacuum.

## Couplings

Write $d=lK$, $J=[\mathrm{lo}+C,\mathrm{lo}+3C]$ with $C=C_1>0$, and $V_i=L(id)^4$. Fix any witness $u$ of [`FiveAt`](../overlap_pressure_ratio_20261231/PressureRatio/Inputs.lean). In particular $0<u_i\le 1$, $-\log u_i=o(V_i)$, and the estimate on the negative energy uses this $u$. Suppose that for late $i$ and then late $N$,

$$
\int_J \frac{Z_A(x,id,N)}{Z_A(x,id,N)+u_i Z_P(x,id,N)}\,dx\ \ge\ \eta.
$$

This is [`RawFloor`](SelectedVacua/Numerator.lean). Both finite vacua are evaluated at the same coupling with their prescribed geometries. The full statement of [`pressure_set`](SelectedVacua/Pressure.lean) gives a measurable $E\subseteq J$ with $|E|\ge\eta$. Each point of $E$ passes every prescribed test $Q_n$. At each point there are increasing period and cutoff subsequences satisfying both the original energy choice and the lower bound for the compensated vacuum. The cutoff limit comes first. The cutoff onset may depend on the period. The two subsequences may depend on the coupling. The witness in `PressureFive` already supplies some strictly positive $\eta$.

Here is why the entire floor survives. For integrable rows $f_i\le1$ with eventual integral at least $\eta$ and nonnegative $h_i$ with bounded integrals, consider the points admitting some $\delta>0$ and infinitely many indices with

$$
 f_i(x)>\delta,\qquad h_i(x)<1/\delta.
$$

[Countable margins](SelectedVacua/Crossing.lean) and a [common set](SelectedVacua/CommonSet.lean) of agreement with measurable versions give a measurable representative inside any prescribed full-measure test. If this set had measure less than $\eta$, subtract its indicator from each $f_i$. The modified rows still have a strictly positive integral floor. The [crossing argument](SelectedVacua/Exclusion.lean) yields a return outside the set, contradicting agreement there. This proves [the area bound](SelectedVacua/Area.lean). Here we apply it to the [limiting complementary fraction and exponential price of the deficit](SelectedVacua/Recurrent.lean) on the energy subsequence, then [restore the original quantities](SelectedVacua/Select.lean). This argument does not require a measurable choice of subsequences or theories.

For existence alone, the full-measure test assumption can be weakened. The **outer measure of the union** of all failures inside $J$ may be strictly below $\eta$. Apply [`within_budget`](SelectedVacua/Budget.lean) before using the remaining programme hypotheses. [`admission`](SelectedVacua/Rejected.lean) and [`under_budget`](SelectedVacua/BudgetFinal.lean) handle both masses and both scalar inputs. The strict threshold is sharp for the recurrence argument. In the [example](SelectedVacua/Boundary.lean) take $B$ to have half the measure, $h_i=0$ and $f_i=(i+2)^{-1}+(1-2/(i+2))1_B$. All fractions lie strictly between zero and one, their integrals equal $|B|$ and the return set is exactly $B$. Rejecting $B$ loses every return. This is an abstract example. It makes no assertion about the physical vacuum functions.

## What is fixed in the limit

Fix one of the programmes just obtained. [`Family`](SelectedVacua/Family.lean) retains the following three facts.

1. Every pair of strictly increasing subsequences can be [refined to a Schwinger limit](SelectedVacua/Refinement.lean).
2. For **each** selection $s$ with the original magnetic detection property, the [specified selection](SelectedVacua/Sector.lean) is [resolved](SelectedVacua/Outcome.lean). It gives a probability space of vacua $v$ and one $\xi\ne0$ for that selection. The limit uses the prescribed renormalization on precisely the axes of $s$. Every time-ordered word of $s.S$ equals the integral of the corresponding vacuum correlation. In almost every vacuum $a$ there is a number $z_a$ with $z_a^2=\xi$ and
   $$
     \langle\Omega_a,\phi_a(f)\Omega_a\rangle=z_a\int f
   $$
   for every test $f$. The proof uses the original ring relation and the [vacuum value](SelectedVacua/Outcome.lean) in the same sector as `SYM` and `NoNumber`.
3. The input [magnetic signal](../overlap_magnetic_vacuum_20261231/MagneticVacuum/Signal.lean) gives a pair of axes on which every further pair has a refinement with this conclusion. See [`Family.all_further`](SelectedVacua/Persistence.lean). For an already resolved selection there is a stronger stability statement. Its $v$, $\xi$ and ordered readout serve **all** further thinnings, with no new limit choice. The convergence proof in [Thinning](SelectedVacua/Thinning.lean) also permits a separate inner subsequence at each selected period.

The proof follows [the energy and sector construction](SelectedVacua/Limit.lean), [the chiral charges](SelectedVacua/Charges.lean) and [the realized programme](SelectedVacua/Programme.lean). It uses the reconstructed continuum limits. It does not identify an arbitrary preassigned placeholder for those limits. [Return](SelectedVacua/Return.lean) transports the statements back from the restricted alphabet of [NativeStages](../overlap_native_stages_20270101/) to the original maps, using equality on each fixed ordered test with the same subsequence indices. [The trajectory proof](SelectedVacua/Trajectory.lean) composes those indices and restores literal equality on the exact-zero branch. On the other branch only the massless reductions of the trajectories have to agree.

No common $\xi$ across different limits or couplings, uniform lower bound on $|\xi|$, or full-measure conclusion for a general positive floor follows here. The pressure estimates, on-trajectory data, magnetic signal and other physical leaves remain inputs. The proof does not supply an unconditional lattice model. [Verification and input counts](RECEIPT.md).

[Group 6 claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8275012126) · adjoint overlap #305 E15.2 and #1686. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2844 instructions](../overlap_native_stages_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$STAGES` to its verified NativeStages output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --affine "$AFFINE" --four "$FOUR" --links "$LINKS" \
  --twist "$TWIST" --weight "$WEIGHT" --columns "$COLUMNS" --readings "$READINGS" --flow "$FLOW" \
  --visible "$VISIBLE" \
  --native "$NATIVE" \
  --bounds "$BOUNDS" \
  --delay "$DELAY" \
  --windows "$WINDOWS" --index-root "$INDEX_ROOT" \
  --stages "$STAGES" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
