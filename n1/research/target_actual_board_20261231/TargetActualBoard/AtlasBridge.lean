import TargetActualBoard.ActualBoardLaw
import TargetActualBoard.CenteredGridGeometry
import TargetCellBounds.SelectRows
import TargetProductAtlas.TableRoot
import TargetProductAtlas.Distributions

/-! # End-to-end bridge into `TargetCellBounds` and `TargetProductAtlas`

Connects the actual `Paper.Target` torus reflection/shift structure (`TargetActualBoard.ActualBoardLaw`)
and `TargetProductPeriods.centered_grid` (`TargetActualBoard.CenteredGridGeometry`) straight into:
- `TargetReconstruction.Cells.selected_bounds` (`CutoffLimits` + `BoundedProducts`),
- `TargetReconstruction.UniformOrder.select_distributions` (`CompactDistributions`),
- `TargetReconstruction.UniformOrder.table_result` (`LatticeLimit`), and
- `TargetReconstruction.UniformOrder.table_root` (`Paper.SuperYangMills`),

keeping all remaining physical analytic hypotheses (`ActualTwoVectorRP`, `ActualHomogeneousBounds`,
`MarkedOrders`, `EvenComparison`, `MarkedTable`, continuum `Euclidean`/`LabelLaws`/`UpperFluxLaws`/
`ShortDistance`) completely explicit in the theorem signatures. -/

set_option autoImplicit false
noncomputable section

namespace TargetActualBoard
open Filter Topology Set MeasureTheory Paper TargetReconstruction
  TargetReconstruction.Cells TargetReconstruction.UniformOrder
open scoped SchwartzMap

/-! ## 1. From `ActualBoard` realizations to `GridFills` and `CanonicalRow` -/

/-- If every placed configuration `(j, q)` of `u : Factors k` on the grid `(M, H, h)` is realized
by an `ActualBoard` on `Paper.expectation` with `ActualTwoVectorRP` and `ActualHomogeneousBounds`,
then `TargetCellBounds.GridFills` holds immediately (with `Fills.vacuum` discharged by `Paper.step03`
and `PositivePairs.shift` discharged by `actual_expectation_shift`). -/
theorem gridFills_of_actualBoard {k M H : ℕ} [NeZero H] {h : ℝ}
    {s : Fin k → Orders} {C E : ℝ} {u : Factors k} {z : ℂ}
    {N : ℕ+} {m_cell : ℕ} {β : ℝ} {c : SU2 → ℝ} (hc : IsCutoff c)
    (hplace : ∀ (j : Fin 4 → ZMod M) (q : Fin k → Index), Placed M h j q u →
      ∃ (X : Type) (_ : Finite X) (tag : X → Cell H) (ρ : Fin 4 → X → X)
        (B : ActualBoard N H m_cell (hasTag tag) ρ) (sc : ℂ) (a : Index → X),
        ActualHomogeneousBounds B β c (fun i => reduce H (q i)) (fun i => jets (s i) (u i)) C E sc ∧
        ActualTwoVectorRP B β c ∧
        Board.Tiling H (hasTag tag) a ∧
        (∀ i, tag (a (rep i)) = i) ∧
        expectation β c (B.obs a) = z) :
    GridFills M H h s C E u z := by
  intro j q hq
  obtain ⟨X, hfin, tag, ρ, B, sc, a, hhom, hrp, hper, hlay, hval⟩ := hplace j q hq
  letI := hfin
  rw [← hval]
  exact B.certified β hc hhom hrp hper hlay

/-- Instantiate `TargetCellBounds.CanonicalRow` on a `centered_grid` row `p` (with `2 * b ≤ d p`)
using our explicit `centeredGrid_unitCellGrid`, given only `GridFills` and cutoff-limit agreement
`A n - physicalWord (P.cell p n) c l u → 0`. -/
theorem canonicalRow_on_centered_grid {k : ℕ} {c : SU2 → ℝ} {B : ℕ+} {d : ℕ → ℝ}
    {M : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z)
    {l : Fin k → Paper.Field} {D : Box k} {s : Fin k → Orders} {C E b : ℝ} {p : ℕ}
    (hdp : 2 * b ≤ d p)
    (hcomp : ∀ u : Factors k, InBox u D →
      ∃ A : ℕ → ℂ,
        (∀ᶠ n in atTop,
          GridFills ((M p n : ℕ) * (B : ℕ)) 1 (fixedSpacing d (tiledSize B M) p n) s C E u (A n)) ∧
        Tendsto (fun n => A n - physicalWord (P.cell p n) c l (fun i => u i)) atTop (𝓝 0)) :
    CanonicalRow (P.cell p) c l D s C E b :=
  ⟨centeredGrid_unitCellGrid P hdp, hcomp⟩

/-- Multi-cell version: instantiate `TargetCellBounds.CanonicalRow` on a `centered_grid` row `p`
with `2 * H_row p` cells per axis (`M = multiCellFactor H_row K`). -/
theorem canonicalRow_on_multiCell_centered_grid {k : ℕ} {c : SU2 → ℝ} {B : ℕ+} {d : ℕ → ℝ}
    {H_row : ℕ → ℕ+} {K : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B (multiCellFactor H_row K))
      (fixedSpacing d (tiledSize B (multiCellFactor H_row K))) β Z)
    {l : Fin k → Paper.Field} {D : Box k} {s : Fin k → Orders} {C E b : ℝ} {p : ℕ}
    (hdp : 2 * (H_row p : ℝ) * b ≤ d p)
    (hcomp : ∀ u : Factors k, InBox u D →
      ∃ A : ℕ → ℂ,
        (∀ᶠ n in atTop,
          GridFills ((K p n : ℕ) * (B : ℕ)) (H_row p : ℕ)
            (fixedSpacing d (tiledSize B (multiCellFactor H_row K)) p n) s C E u (A n)) ∧
        Tendsto (fun n => A n - physicalWord (P.cell p n) c l (fun i => u i)) atTop (𝓝 0)) :
    CanonicalRow (P.cell p) c l D s C E b :=
  ⟨centeredGrid_multiCellGrid P hdp, hcomp⟩

/-! ## 2. Bridges straight into `selected_bounds`, `select_distributions`, and `table_root` -/

/-- On the actual `centered_grid` cutoff `c` (discharging `Path` and `CenteredRows` unconditionally
from `TargetProductPeriods.centered_grid` and `Paper.step11`), explicit `MarkedOrders` and
`EvenComparison` yield `CutoffLimits` and `BoundedProducts` via `TargetCellBounds.selected_bounds`. -/
theorem centered_grid_selected_bounds :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ,
      ∀ (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
        (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      (∀ m, 0 < d m) → Tendsto d atTop atTop →
      (∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) →
      (∀ m, Tendsto (β m) atTop atTop) →
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
      ∃ (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z),
        CenteredRows (tiledSize B M) c ∧
        (MarkedOrders P → EvenComparison P →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            CutoffLimits c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z) ∧
            BoundedProducts c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z)) := by
  obtain ⟨B₀, hB₀⟩ := centered_grid
  refine ⟨B₀, fun B hB => ?_⟩
  obtain ⟨c, hc⟩ := hB₀ B hB
  refine ⟨c, fun d M β Z hd hdt hM hβ hZ => ?_⟩
  obtain ⟨P, hcent, _⟩ := hc d M β Z hd hdt hM hβ hZ
  exact ⟨P, hcent, fun hOrd hEven => selected_bounds P hcent hOrd hEven⟩

/-- On the actual `centered_grid` cutoff `c`, explicit `MarkedOrders` and `EvenComparison` yield
a common subsequence `(φ, g)` with `CutoffLimits`, `JointBudget`, and `CompactDistributions` via
`TargetProductAtlas.select_distributions`. -/
theorem centered_grid_select_distributions :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ,
      ∀ (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
        (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      (∀ m, 0 < d m) → Tendsto d atTop atTop →
      (∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) →
      (∀ m, Tendsto (β m) atTop atTop) →
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
      ∃ (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z),
        CenteredRows (tiledSize B M) c ∧
        (MarkedOrders P → EvenComparison P →
          ∃ φ g : ℕ → ℕ, StrictMono φ ∧ StrictMono g ∧
            CutoffLimits c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z) ∧
            JointBudget c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z) ∧
            CompactDistributions c (depths φ (tiledSize B M))
              (depths φ (fixedSpacing d (tiledSize B M))) (depths φ β) (depths φ Z) g) := by
  obtain ⟨B₀, hB₀⟩ := centered_grid
  refine ⟨B₀, fun B hB => ?_⟩
  obtain ⟨c, hc⟩ := hB₀ B hB
  refine ⟨c, fun d M β Z hd hdt hM hβ hZ => ?_⟩
  obtain ⟨P, hcent, _⟩ := hc d M β Z hd hdt hM hβ hZ
  exact ⟨P, hcent, fun hOrd hEven => select_distributions P hcent hOrd hEven⟩

/-- Full root bridge into `TargetProductAtlas.table_root` (`Paper.SuperYangMills`) on the literal
`centered_grid` lattice, with `Path` and `CenteredRows` discharged unconditionally and all
remaining analytic / continuum-target hypotheses explicitly isolated in the signature. -/
theorem centered_grid_table_root :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ,
      ∀ (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
        (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      (∀ m, 0 < d m) → Tendsto d atTop atTop →
      (∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) →
      (∀ m, Tendsto (β m) atTop atTop) →
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
      ∃ (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z),
        CenteredRows (tiledSize B M) c ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
          {o : Ops V} {o' : Ops (Paper.Field → ℂ)}
          {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V}
          {der : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ},
          (∃ v : ℕ → V, Submodule.span ℂ (Set.range v) = ⊤) →
          CenteredPoints G j →
          MarkedOrders P →
          EvenComparison P →
          MarkedTable G j P →
          Euclidean o G →
          TargetLabels o o' j →
          LabelLaws G j der δ (fun α => o.adjointVariation (δ α)) z y w →
          UpperFluxLaws o G j δ z y →
          ShortDistance o G j →
          SuperYangMills := by
  obtain ⟨B₀, hB₀⟩ := centered_grid
  refine ⟨B₀, fun B hB => ?_⟩
  obtain ⟨c, hc⟩ := hB₀ B hB
  refine ⟨c, fun d M β Z hd hdt hM hβ hZ => ?_⟩
  obtain ⟨P, hcent, _⟩ := hc d M β Z hd hdt hM hβ hZ
  exact ⟨P, hcent, fun span h₀ hOrd hEven hTbl hE hH hLaws hFlux hSD =>
    table_root span P hcent h₀ hOrd hEven hTbl hE hH hLaws hFlux hSD⟩

end TargetActualBoard
