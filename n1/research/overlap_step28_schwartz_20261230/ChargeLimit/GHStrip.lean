import ChargeLimit.GHProfile

/-! A uniform fifth-derivative bound holds on an explicit interval on the whole radial strip, including zero relative mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m₀ : ℝ} {p : Base}

lemma wt_bound (c : Root) : |(wt c:ℝ)| ≤ 1 := by fin_cases c <;> norm_num [wt]

lemma shift_safe (hp : (r,h,u) ∈ strip) (hs : |s| ≤ 1/16) (c : Root) (i : Fin 4) :
    Safe r h (shift c i s u) := by
  have ht : |(wt c:ℝ)*s| ≤ 1/16 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_bound c)).trans hs
  right
  constructor
  · intro e
    have hu := eq_neg_of_add_eq_zero_left e
    have hh : 1/2 ≤ ‖u‖ := hp.2.2.1.1
    rw [hu,norm_neg,norm_smul,Annulus.axis_norm,mul_one,Real.norm_eq_abs] at hh
    linarith
  intro a
  have hr : r ∈ Icc 0 (4 * Real.pi) := hp.1
  have ha : |r * u a| ≤ Real.pi := hp.2.2.2 a
  rw [shift,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Infrared.axis_apply,mul_add]
  refine (abs_add_le _ _).trans_lt ?_
  split
  · rw [mul_one,abs_mul r ((wt c:ℝ)*s),abs_of_nonneg hr.1]
    have hh := mul_le_mul hr.2 ht (abs_nonneg _) (by positivity)
    linarith [Real.pi_pos]
  simp only [mul_zero,abs_zero,add_zero]
  linarith [Real.pi_pos]

theorem bound (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ strip, ∀ s : ℝ, |s| ≤ 1/16 →
      ‖iteratedDeriv 5 (family i p) s‖ ≤ C := by
  let D := strip ×ˢ Icc (-(1/16:ℝ)) (1/16)
  have hc : ContinuousOn (fun x : Data => iteratedDeriv 5 (family i x.1) x.2) D := by
    rintro ⟨⟨r,h,u⟩,s⟩ ⟨hp,hs⟩
    exact (iterate_s (profile_s i (strip_safe hp) (fun c =>
      shift_safe hp (abs_le.mpr hs) c i)) 5).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (strip_compact.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨max C 0,le_max_right _ _,fun p hp s hs =>
    (hC (p,s) ⟨hp,abs_le.mp hs⟩).trans (le_max_left _ _)⟩

end ChargeLimit.VectorLoop.Holonomy
