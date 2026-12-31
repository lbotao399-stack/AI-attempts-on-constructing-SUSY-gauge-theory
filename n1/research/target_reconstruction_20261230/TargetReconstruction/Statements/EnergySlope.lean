import TargetReconstruction.Statements.EnergyInputs

/-!
# The vacuum energy without a growth estimate: statement (Step 30 (a), the clause `UpperFluxLaws.vacuum`)

`EnergyInputs` contains `growth`: the energy of one period is at most `C e^{η H}` in the deficit `H` (Vacuum energy, Lemma 6 (b)). The packet `overlap_energy_selection_20261231` (Lean 4.19, on main) selects the trajectory without it. This file states the same for
the model of `EnergyInputs.lean`:

* `Energy.Model.GoodNoGrowth`: the list of estimates without `growth`;
* `Energy.SelectionNoGrowth`: the selection, closed, with the conclusion of `SlopeSelection.lattice_limits`;
* `Energy.Model.InnerTie`, `EnergyInputsNoGrowth`, `RootFromEnergyNoGrowth`: the tie on the shorter window, the inputs and the root.

**Changes against `Good`.** All clauses that are not in this table are the clauses of `Good`, unchanged.

| `Good` | here | reason |
|---|---|---|
| `growth` | dropped | not used by the new selection |
| `point`: `Z_A` is not small at one coupling, in all volumes | `scalar` | see below |
| `lt : lo + C₁ < hi` | `space : lo + 4 C₁ ≤ hi` | the window is `[lo + C₁, hi - C₁]`, and the induction for `scalar` needs its length to be at least `2 C₁`. In the note `lo = 0`, `hi = R_x/8`, and `C₁ < R_x/100` for large `x` (after (15)) |
| `V`, `volume`: `V (i + k) = Q V i` with some `Q > 1` | `one`, `volume`: `1 ≤ V i`, `81 V i ≤ V (i + k)` | in the note `V i = 3^{4i}`, and `k` is a positive multiple of the exponent of `L`. The induction needs a factor larger than 2 |

**The clause `scalar`.** The box `(i + k, N)` at the coupling `δ` and the box `(i, N + K)` at the coupling `δ'` are the same lattice. If the bare couplings are equal, `Z_A` is the same number, and only the scalar factor in `F` differs, by at most `e^{η V}`. This is Division periods §2, (2), for `K` steps;
the note finds some `δ` for each `δ'`, and here all pairs with equal bare couplings are taken, which is the same, since the bare coupling is strictly increasing in `δ` (`rate`). In Lean 4.19 it is the leaf `Recon.ScalarShift` together with the equality of the two partition functions. For `FP` no clause is
needed: `ratio` and `same` give the same comparison.

**Why `scalar` and not `magnetic`.** The packet has two lower bounds at one point: `point` for `Z_A` and `magnetic` for `Z_P`. Both follow, on paper, from `small`, `twist`, `size`, `shift`, `rate`, `coupling` and `scalar`, by induction in the period and the inequality of three lines; in Lean 4.19
these are `Recon.OnePt.onePoint` and `SlopeSelection.magnetic_point`. For `point` in the first `k` boxes `twist` holds for large `N` only; for the finitely many other pairs `(i, N)` with `i < k` one uses `0 < Z_A` from `real`. With `magnetic` as a clause one would have two estimates in all volumes in place of one comparison of two adjacent boxes. So there is one estimate less.

**What remains an estimate:** `size`, `scalar`, `twist`, `small`, `coupling`, `shift` and `sign`. None is proved for any lattice. `scalar` is not a consequence of `Good`: there `point` bounds `F` at one coupling only. On paper `sign` (Lemma 7) still uses the estimates (19) and (21) of the vacuum energy note, at bounded deficit and one fixed size of the cells; only the arbitrarily small cells of Lemma 6 (b) are no longer needed.

**It is an exchange for `growth` and `point`, and no step is finished.** As in `EnergyInputs.lean` the statements of existence are equivalent to `WordInputs` once the selection is proved, because a model with constant partition functions satisfies the list. The use of the text is the model of the notes.

**The tie** is `Energy.Model.Tie` with the shorter window, so it asks for less. The rules of `EnergyInputs.lean` on the order of the choices and on circles hold here too: a proof of `sign` or of `InnerTie` must not use that the energy is zero.

This file has definitions only, except for the composition. `SelectionNoGrowth` is proved in `TargetReconstruction/Energy/Slope/Selection.lean`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology
noncomputable section

namespace Energy

/-- The couplings for which the trajectory is selected. -/
def Model.window (X : Model) : Set ℝ := Icc (X.lo + X.C₁) (X.hi - X.C₁)

/-- **The estimates without `growth`**, uniform in period and cutoff. -/
structure Model.GoodNoGrowth (X : Model) : Prop where
  R : 0 < X.R
  lo : 0 ≤ X.lo
  hi : X.hi ≤ X.R / 8
  C₁ : 0 < X.C₁
  space : X.lo + 4 * X.C₁ ≤ X.hi
  one : ∀ i, 1 ≤ X.V i
  volume : ∀ i, 81 * X.V i ≤ X.V (i + X.k)
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (X.F i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F i N z‖ ≤ Real.exp (M * X.V i) ∧ ‖X.FP i N z‖ ≤ Real.exp (M * X.V i)
  real : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, (X.F i N δ).im = 0 ∧ 0 < (X.F i N δ).re ∧ (X.FP i N δ).im = 0 ∧ 0 ≤ (X.FP i N δ).re ∧ (X.b i N δ).im = 0
  ratio : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, X.rat i N δ = (X.FP i N δ).re / (X.F i N δ).re
  twist : ∀ i, ∀ δ ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP i N δ).re ≤ (X.F i N δ).re + ε
  small : ∃ A : ℝ, ∀ i < X.k, ∀ N, ∀ δ ∈ Icc X.lo X.hi, Real.exp (-A) ≤ (X.FP i N δ).re
  coupling : ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (X.b i N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖deriv (X.b i N) z‖ ≤ C
  rate : ∃ c > 0, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → c * (y - x) ≤ (X.b i N y).re - (X.b i N x).re
  same : ∀ i N, X.q (i + X.k) N = X.q i (N + X.K)
  shift : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re
  /-- One lattice as two boxes: at equal bare coupling the normalized `Z_A` of the larger box is not much smaller. -/
  scalar : ∃ η : ℝ, ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∀ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re →
    (X.F i (N + X.K) δ').re ≤ Real.exp (η * X.V (i + X.k)) * (X.F (i + X.k) N δ).re
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε

/-- **Closed: no lattice and no field.** As `Selection`, without `growth`. One sequence `c` of cutoffs and one sequence `q` of periods are chosen before the coupling. For almost every coupling of the window the limits exist at each period with a ratio in `(0, 1]`, the energies tend to zero along `q`, and the
deficits are bounded along a subsequence `s`, which may depend on the coupling. In Lean 4.19 this is `SlopeSelection.selection` (Guo Shaoyang), whose hypotheses `Facts` have `point`, `magnetic` and the upper bound of `rate` in place of `scalar`. -/
def SelectionNoGrowth : Prop :=
  ∀ X : Model, X.GoodNoGrowth → ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ H r e : ℕ → ℝ → ℝ, ∀ᵐ δ : ℝ ∂volume.restrict X.window,
    δ ∈ Ioo X.lo X.hi ∧ (∀ i, X.At δ i c (H i δ) (r i δ) (e i δ) ∧ r i δ ≤ 1) ∧ Tendsto (fun n => e (q n) δ) atTop (𝓝 0) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℝ, ∀ n, H (q (s n)) δ ≤ B

/-- **The tie on the window.** As `Model.Tie`; only the interval of the couplings is shorter. -/
def Model.InnerTie (X : Model) : Prop :=
  ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∀ᵐ δ : ℝ ∂volume.restrict X.window, ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r e : ℕ → ℝ) (B : ℝ),
    (∀ n, X.At δ (q (s n)) c (H n) (r n) (e n)) → (∀ n, H n ≤ B) →
      ∃ (D : LatticeCore) (a : ℝ) (t : ℕ → ℕ), 0 < a ∧ StrictMono t ∧ Tendsto (fun n => e (t n)) atTop (𝓝 (a * D.energy))

end Energy

/-- **Inputs with the partition functions, without `growth`.** -/
structure EnergyInputsNoGrowth where
  X : Energy.Model
  good : X.GoodNoGrowth
  tie : X.InnerTie

/-- **The root with the partition functions, without `growth`.** -/
def RootFromEnergyNoGrowth : Prop := Nonempty EnergyInputsNoGrowth → Paper.SuperYangMills

/-! ## The composition -/

theorem wordInputs_of_energyNoGrowth (h : Energy.SelectionNoGrowth) (I : EnergyInputsNoGrowth) : Nonempty WordInputs := by
  obtain ⟨c, q, hc, hq, H, r, e, all⟩ := h I.X I.good
  have pos : volume I.X.window ≠ 0 := by
    have h0 := I.good.C₁
    have h1 := I.good.space
    have h2 : I.X.lo + I.X.C₁ < I.X.hi - I.X.C₁ := by linarith
    simp only [Energy.Model.window, Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict I.X.window)) := ae_neBot.2 fun h => pos (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨_, hA, he, s, hs, B, hB⟩, hT⟩ := (all.and (I.tie c q hc hq)).exists
  obtain ⟨D, a, t, ha, ht, hD⟩ := hT s hs (fun n => H (q (s n)) δ) (fun n => r (q (s n)) δ) (fun n => e (q (s n)) δ) B (fun n => (hA _).1) hB
  have zero := tendsto_nhds_unique hD (he.comp (hs.comp ht).tendsto_atTop)
  exact ⟨D.toWordInputs ((mul_eq_zero.1 zero).resolve_left ha.ne').le⟩

theorem rootFromEnergyNoGrowth_of (h : Energy.SelectionNoGrowth) (r : RootFromWords) : RootFromEnergyNoGrowth := fun ⟨I⟩ => r (wordInputs_of_energyNoGrowth h I)

end
end TargetReconstruction
