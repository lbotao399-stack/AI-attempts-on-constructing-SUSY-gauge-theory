import ChargeLimit.Periodic.Axes

/-! Quantitative finite-amplitude experiment. No compactness choice of a radius depending on each period or on a target accuracy. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}

theorem polynomial (hm : 0 < m) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {N : ℕ+}, 4 ≤ N.val → ∀ {t : ℝ}, t ≠ 0 →
      |t| * (N.val:ℝ)^2 < δ → ∀ {i j : Fin 4}, i ≠ j →
      Secant.Regular N i j m t ∧
      |Secant.gauge N i j m t - Holonomy.gauge N i j m| ≤ K * (|t| * (N.val:ℝ)^3)^2 ∧
      |Secant.joint N i j m t - Holonomy.combined N i j m| ≤ K * (|t| * (N.val:ℝ)^3)^2 := by
  obtain ⟨δ,K,hd,hk,he⟩ := finite hm
  obtain ⟨M,hM,h⟩ := uniform_growth hm
  refine ⟨δ,2*(K+M/8),hd,by positivity,?_⟩
  intro N hn t hz ht i j e
  obtain ⟨hr,hg,hj⟩ := he hn e hz ht
  obtain ⟨h₁,h₂⟩ := h N e
  exact ⟨hr,hg.trans (loss_le t K hM h₁),hj.trans (loss_le t K hM h₂)⟩

end ChargeLimit.VectorLoop.WindowBound
