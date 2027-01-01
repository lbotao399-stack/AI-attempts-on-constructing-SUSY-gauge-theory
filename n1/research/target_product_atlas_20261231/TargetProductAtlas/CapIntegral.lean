import TargetProductAtlas.CapsWeight

/-! Uniform integral domination at the row limit yields a bound before the cutoff is removed. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {b u v : TestSpace (Sites k)} {K : Set (Sites k)} {g : ℕ → ℕ}

def modesAt (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (b : TestSpace (Sites k)) (m : ℕ) (ξ : Frequency k) :=
  capLimit (fun n => response c N a β Z l m n b ξ)

theorem before_limit (p : RowWeight c N a β Z l b) (q : DiskWeight c N a β Z l b)
    (hw : ∀ y ∈ K, b y = 1) {f : TestSpace (Sites k)} (hf : f ∈ testsOn K) :
    ∀ᶠ m in atTop, AEStronglyMeasurable (modesAt c N a β Z l b m) ∧
      Tendsto (fun n => latticeForm c N a β Z l m n f) atTop
        (𝓝 (∫ ξ, modesAt c N a β Z l b m ξ * transformed (chart (Sites k)) f ξ)) := by
  obtain ⟨r,hr⟩ := p
  obtain ⟨_,_,_,ht⟩ := q
  filter_upwards [hr,ht] with m hm he
  obtain ⟨B,_,hB⟩ := hm
  exact inner_read m (fun _ => b) (Eventually.of_forall fun ξ => (he ξ).cap.1)
    (B := B) (p := r) (hB.mono fun _ hn => ⟨hw,hn⟩) f hf

theorem integral_bounded (q : DiskWeight c N a β Z l b) (f : TestSpace (Sites k)) :
    ∃ L : ℝ, ∀ᶠ m in atTop,
      ‖∫ ξ, modesAt c N a β Z l b m ξ * transformed (chart (Sites k)) f ξ‖ ≤ L := by
  let t := transformed (chart (Sites k)) f
  obtain ⟨B,r,_,ht⟩ := q
  refine ⟨∫ ξ, B * (weight r ξ * ‖t ξ‖),?_⟩
  filter_upwards [ht] with m hm
  refine norm_integral_le_of_norm_le ((integrable_majorant t r).const_mul B)
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm ξ).cap.2 (norm_nonneg _)

end
end TargetReconstruction.UniformOrder
