import SelectedSector.ScalarWindows
import SelectedSector.HeatChain

/-! Reconstruct a physical translation by scalar polynomials in
one positive Euclidean time step. Clip the logarithm away from
zero before approximating it. There is no estimate on coefficient
variation and there is no interchange with the regulator limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz

def clippedPhase (t : ℝ) (n : ℕ) (x : ℝ) :=
  timePhase (-Real.log (max x (1/((n:ℝ)+1)))) t

theorem clippedPhase.continuous (t : ℝ) (n : ℕ) : Continuous (clippedPhase t n) := by
  have h : Continuous (fun x : ℝ => Real.log (max x (1/((n:ℝ)+1)))) :=
    (continuous_id.max continuous_const).log (fun _ => (lt_max_of_lt_right (by positivity)).ne')
  unfold clippedPhase timePhase
  fun_prop

theorem clippedPhase.literal (t E : ℝ) : ∀ᶠ n in atTop,
    clippedPhase t n (Real.exp (-E)) = timePhase E t := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (Real.exp_pos (-E)))] with n h
  rw [clippedPhase,max_eq_left h.le,Real.log_exp,neg_neg]

theorem phase_part (t : ℝ) (u : ℂ → ℝ) (hc : Continuous u) (hu : ∀ z, |u z| ≤ ‖z‖) :
    ∃ P : ℕ → Polynomial ℝ, (∀ n, ∀ x ∈ Icc (0:ℝ) 1, |(P n).eval x| ≤ 2) ∧
      ∀ E : ℝ, 0 ≤ E →
        Tendsto (fun n => (P n).eval (Real.exp (-E))) atTop (𝓝 (u (timePhase E t))) := by
  have ex (n : ℕ) := exists_polynomial_near_of_continuousOn 0 1
    (u ∘ clippedPhase t n) (hc.comp (clippedPhase.continuous _ _)).continuousOn
    (1/((n:ℝ)+1)) (by positivity)
  choose P h using ex
  refine ⟨P,?_,fun E hE => ?_⟩
  · intro n x hx
    have a := h n x hx
    have b := hu (clippedPhase t n x)
    have e : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    rw [Function.comp_apply,abs_lt] at a
    have h₀ : ‖clippedPhase t n x‖ = 1 := timePhase_norm _ _
    rw [abs_le] at b ⊢
    constructor <;> linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [clippedPhase.literal t E] with n hn
  rw [←hn,Real.norm_eq_abs]
  exact (h n _ ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE)⟩).le

#print axioms XuGap.SelectedSector.clippedPhase
#print axioms XuGap.SelectedSector.clippedPhase.continuous
#print axioms XuGap.SelectedSector.clippedPhase.literal
#print axioms XuGap.SelectedSector.phase_part
end XuGap.SelectedSector
