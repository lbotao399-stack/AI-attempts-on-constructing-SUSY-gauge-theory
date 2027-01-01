import ChargeLimit.AliasConversion

/-! The full signed response in actual minimized classical units at zero and nonzero amplitude. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}
variable {A B : Edges N} {V : Edges (N*2)}
open Screening (shape tone rootOf mesh wilsonCost)
variable {cut : Lattice N}
open HardStep (schurCost coefficient measuredSigned Regime)
variable {β R W C : ℝ} {c : SU2 → ℝ}
variable {α : Type} {l₀ : Filter α} {n : α → ℕ+} {b₀ τ : α → ℝ}

def integrated (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  measuredSigned β c i j N t * (wilsonCost N / schurCost i j N)

lemma zero (n : 1 < N.val) (e : i ≠ j) (β : ℝ) (c : SU2 → ℝ) :
    integrated β c i j N 0 = β * (coefficient β c i j N / schurCost i j N - 1) := by
  have hw := (Screening.cost_pos n).ne'
  have hs := (strict n e).1.ne'
  rw [integrated,HardStep.original]
  field_simp

theorem logarithm (hc : IsCutoff c) (e : i ≠ j) (hR : 0 < R) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ {N : ℕ+}, n₀ ≤ N.val → ∀ {β t : ℝ},
      Regime R W N β t →
        |integrated β c i j N t - 2/(3*Real.pi^2) * Real.log N.val| ≤ C := by
  obtain ⟨C,hC,n₀,h⟩ := HardStep.estimates hc e hR hW
  have hs := slope_pos
  have hp := scale_pos
  refine ⟨C+(C+slope)*errorScale,by positivity,max n₀ 2,?_⟩
  intro N n β t hr
  exact convert_scale (by omega) e (h ((le_max_left _ _).trans n) hr).2

theorem joint (hc : IsCutoff c) (e : i ≠ j) (hR : 0 < R) (hW : 0 ≤ W)
    (hn : Tendsto (fun y => (n y).val) l₀ atTop)
    (hw : ∀ᶠ y in l₀, Regime R W (n y) (b₀ y) (τ y)) :
    Tendsto (fun y => integrated (b₀ y) c i j (n y) (τ y) / Real.log (n y).val)
      l₀ (𝓝 (2/(3*Real.pi^2))) := by
  obtain ⟨C,_,n₀,h⟩ := logarithm hc e hR hW
  apply HardStep.slope (C:=C) hn
  filter_upwards [hn.eventually (eventually_ge_atTop n₀),hw] with y hy hr
  exact h hy hr

theorem coefficient_limit (hc : IsCutoff c) (e : i ≠ j) (hR : 0 < R)
    (hn : Tendsto (fun y => (n y).val) l₀ atTop)
    (hb : ∀ᶠ y in l₀, (Gibbs.m (n y):ℝ)^18 ≤ R * b₀ y) :
    Tendsto (fun y => b₀ y * (coefficient (b₀ y) c i j (n y) / schurCost i j (n y) - 1) /
      Real.log (n y).val) l₀ (𝓝 (2/(3*Real.pi^2))) := by
  have hw : ∀ᶠ y in l₀, Regime R 0 (n y) (b₀ y) 0 :=
    hb.mono fun _ h => ⟨h,by simp⟩
  apply (joint hc e hR le_rfl hn hw).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with y hy
  rw [zero hy e]

end ChargeLimit.AxialSchur
