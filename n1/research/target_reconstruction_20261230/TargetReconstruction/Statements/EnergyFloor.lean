import TargetReconstruction.Statements.ProductInputs

/-!
# The energy clauses with one magnetic reading for each retained period

`Partitions.Estimates` asks for two estimates at **all** couplings of the interval and **all** cutoffs: `small` (a lower bound for `Z_P` in the first `k` boxes) and `scalar` (the scalar factors of one lattice, read as two boxes). `FloorInputs` replaces both by one clause:

> `floor`: there is one constant `A` such that for each retained period `i * k` and all **late** cutoffs `N` there is **one** coupling `y` in the interval with `e^{-u} Z_P ≥ exp (-A V)`.

The coupling `y` may depend on the period and on the cutoff. How late `N` has to be may depend on the period.

**The idea and the 4.19 proof are Guo Shaoyang's** (#2545, `n1/research/overlap_first_period_20261231`, the clause `PointFloor`). This file states the same step for the list of `Paper.Target`.

**`floor` is an unproved ESTIMATE**, and this is an exchange: two clauses go, one weaker clause enters. No step of the paper is finished. The only proof of `floor` that we know goes through the two old clauses (Vacuum energy, Lemma 3, for the first boxes; Division periods (2) and the
inequality of three lines for the others). So a reader of the notes has no estimate less to check.

| clause | before (`Estimates`) | here (`FloorEstimates`) |
|---|---|---|
| `small` | `∃ A`, for all `i < k`, all `N`, **all** `δ`: `exp (-A) ≤ e^{-u} Z_P` | gone |
| `scalar` | `∃ η`, for all `i`, all `N`, **all** `δ`, `δ'` at equal bare coupling: `u (i+k) N δ - u i (N+K) δ' ≤ η V (i+k)` | gone |
| `floor` | | `∃ A`, for all `i`, for late `N`, **some** `y`: `exp (-(A * V (i*k))) ≤ e^{-u} Z_P` at the period `i * k` |
| all others | | word for word the same |

**The new list asks no more.** `Estimates` gives `FloorEstimates` (`EnergyFloor/Compose.lean`): `Energy.Slope.magnetic` is the bound at all periods and all cutoffs. **It is not a renaming**: at the other couplings the two partition functions may be arbitrarily small, and nothing compares the scalars of two boxes.

**What the selection gives.** `SelectionFloor` differs from `SelectionNoGrowth` in the conclusion: the limits of deficit, ratio and energy exist at the **selected** periods `q n`, not at every period. At a period that is no multiple of `k` nothing bounds `Z_A` from below, so the deficit may tend to infinity
there. The lists use the limits at selected periods only: `arrays` is asked for them only.

**The proof** (`EnergyFloor/{Anchor,Common,Selection}.lean`). By `twist` and compactness of the holomorphic functions, for late `N` the same coupling bounds `Z_A` too, with `exp (-A V) / 2`. Call a pair (retained period, cutoff) good if both bounds hold. Shift all cutoffs until all pairs of the first period are good. A pair
that is not good is read at the last good pair on its diagonal `(i * k, N) → ((i-1) * k, N + K)`, which is the same chain of lattices. The completed family has both lower bounds at all pairs, so the selection of #2412 (`selection_of_facts`) applies to it. At each period the completed family is the original one for late cutoffs, so the limits
are the original ones. In 4.19 the first pairs are treated with `0 < Z_P`; with the shift of the cutoffs `0 ≤ Z_P` (`partitionP_nonneg`) suffices.

**No circle.** A proof of `floor` must not use the selection, nor that the energy density is zero. `sign`, `arrays` and the clauses in `ArrayCore` are unchanged, with the rules stated in `EnergySlope.lean` and `EnergyOnLattice.lean`.

`RootFromFloor` is conditional. This file has definitions only.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Set
open scoped Topology
noncomputable section

namespace Energy

/-- **The estimates with one magnetic reading for each retained period.** As `GoodNoGrowth`, with `floor` in place of `small` and `scalar`. -/
structure Model.GoodFloor (X : Model) : Prop where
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
  /-- `PointFloor` of #2545: `A` is common to all retained periods; the coupling `y` may depend on the period and on the cutoff. -/
  floor : ∃ A : ℝ, ∀ i, ∀ᶠ N in atTop, ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V (i * X.k))) ≤ (X.FP (i * X.k) N y).re
  coupling : ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (X.b i N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖deriv (X.b i N) z‖ ≤ C
  rate : ∃ c > 0, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → c * (y - x) ≤ (X.b i N y).re - (X.b i N x).re
  same : ∀ i N, X.q (i + X.k) N = X.q i (N + X.K)
  shift : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε

/-- **Closed: no lattice and no field.** As `SelectionNoGrowth`, from `GoodFloor`. The limits are asserted at the selected periods `q n` only; `H n`, `r n`, `e n` belong to the period `q n`. In Lean 4.19 this is the route of #2545 (Guo Shaoyang). -/
def SelectionFloor : Prop :=
  ∀ X : Model, X.GoodFloor → ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧ ∃ H r e : ℕ → ℝ → ℝ, ∀ᵐ δ : ℝ ∂volume.restrict X.window,
    δ ∈ Ioo X.lo X.hi ∧ (∀ n, X.At δ (q n) c (H n δ) (r n δ) (e n δ) ∧ r n δ ≤ 1) ∧ Tendsto (fun n => e n δ) atTop (𝓝 0) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℝ, ∀ n, H (s n) δ ≤ B

/-- **The estimates that remain.** As `Partitions.Estimates`, with `floor` in place of `small` and `scalar`. -/
structure Partitions.FloorEstimates (P : Partitions) : Prop where
  R : 0 < P.R
  lo : 0 ≤ P.lo
  hi : P.hi ≤ P.R / 8
  C₁ : 0 < P.C₁
  space : P.lo + 4 * P.C₁ ≤ P.hi
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (P.F i N) (Metric.ball 0 P.R) ∧ DifferentiableOn ℂ (P.FP i N) (Metric.ball 0 P.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖P.F i N z‖ ≤ Real.exp (M * P.model.V i) ∧ ‖P.FP i N z‖ ≤ Real.exp (M * P.model.V i)
  twist : ∀ i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop, (P.FP i N δ).re ≤ (P.F i N δ).re + ε
  /-- **ESTIMATE, not proved.** For each retained period and all late cutoffs one coupling at which `e^{-u} Z_P` is not much smaller than one. `A` is common to all periods. -/
  floor : ∃ A : ℝ, ∀ i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi, Real.exp (-(A * P.model.V (i * P.k))) ≤ (P.FP (i * P.k) N y).re
  coupling : ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (P.b i N) (Metric.ball 0 P.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) P.R, ‖deriv (P.b i N) z‖ ≤ C
  rate : ∃ c > 0, ∀ i N, ∀ x ∈ Icc P.lo P.hi, ∀ y ∈ Icc P.lo P.hi, x ≤ y → c * (y - x) ≤ (P.b i N y).re - (P.b i N x).re
  shift : ∀ i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi, ∃ δ' ∈ Icc (δ - P.C₁) δ, (P.b (i + P.k) N δ).re = (P.b i (N + P.K) δ').re
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo P.lo P.hi, ∀ c, StrictMono c → ∀ H r e, P.model.At δ i c H r e → H ≤ K → -e ≤ ε
  weak : ∀ i, ∀ δ ∈ Icc P.lo P.hi, Tendsto (fun N => (P.b i N δ).re) atTop atTop

end Energy

/-- `CoreInputs` with `FloorEstimates` in place of `Estimates`. The clause `arrays` is word for word the same. -/
structure FloorInputs (Q : ∀ {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}, ArrayCore c p N β e → Prop) where
  P : Energy.Partitions
  even : ∀ i, ∀ᶠ n in atTop, Even (P.n i n).val
  estimates : P.FloorEstimates
  arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∀ᵐ δ : ℝ ∂volume.restrict P.model.window, ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r e : ℕ → ℝ) (B : ℝ),
    (∀ m, P.model.At δ (q (s m)) c (H m) (r m) (e m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧
        ∃ a : ArrayCore P.c (fun m => P.p (q (s (v m)))) (fun m n => P.n (q (s (v m))) (c (t n))) (fun m n => (P.b (q (s (v m))) (c (t n)) δ).re) (fun m => e (v m)), Q a

/-- **The root with one magnetic reading for each retained period.** Conditional. -/
def RootFromFloor : Prop := AuxiliaryPositive → Nonempty (FloorInputs fun a => a.Products) → Paper.SuperYangMills

end
end TargetReconstruction
