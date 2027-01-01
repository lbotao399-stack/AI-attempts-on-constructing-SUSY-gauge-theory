import ChargeLimit.ReachPulse
import ChargeLimit.ReachMoment

/-! A single pair of constants controls every free covariance and every Schur lift. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}

structure Core (q K : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  scale : 0 < K
  pulse : ∀ {N : ℕ+} (a : Coarse N), Damped q K (cross N a) (lift a)
  kernel : ∀ {N : ℕ+} (i j : I N),
    |inverse N i j| ≤ K * q ^ steps (idx N i) (idx N j)

theorem exists_core : ∃ q K : ℝ, Core q K := by
  obtain ⟨c,hc⟩ := Paper.smooth_cutoff
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨D,hD,h⟩ := L.exponential
  let a := front L.decay (1+L.K) (D*L.K)
  let b := front L.decay L.total (D*L.total)
  have hq := L.decay_pos
  have hk := L.K_pos
  have ht := L.total_pos
  have ha : 0 < a := front_pos hq (by positivity) (by positivity)
  have hb : 0 < b := front_pos hq ht (by positivity)
  refine ⟨L.decay,a+4*b,hq,L.decay_lt,by positivity,?_,?_⟩
  · intro N x
    exact (lift_decay L hD h x).mono hq.le (le_add_of_nonneg_right (by positivity))
  intro N i j
  rw [FreeHessian.entries L,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (mul_le_mul_of_nonneg_left (green_decay L hD h _ _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (by positivity)

end ChargeLimit.LocalResponse
