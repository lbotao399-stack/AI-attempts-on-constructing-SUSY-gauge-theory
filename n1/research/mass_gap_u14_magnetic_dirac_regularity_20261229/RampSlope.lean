import Regularity.WindowSlope

/-!
# A fixed Lipschitz bound for the smooth transition
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

theorem ramp_low_deriv {t : ℝ} (h : t < 1) : deriv ramp t = 0 := by
  have e : ramp =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h] with y p
    exact ramp_low (le_of_lt p)
  exact e.deriv_eq.trans (deriv_const t _)

theorem ramp_high_deriv {t : ℝ} (h : 2 < t) : deriv ramp t = 0 := by
  have e : ramp =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [lt_mem_nhds h] with y p
    exact ramp_high (le_of_lt p)
  exact e.deriv_eq.trans (deriv_const t _)

theorem ramp_deriv_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ y, ‖deriv ramp y‖ ≤ L := by
  obtain ⟨L,p,b⟩ := log_bound
  refine ⟨L,p,fun y => ?_⟩
  rcases lt_or_ge y 1 with h | h
  · rw [ramp_low_deriv h,norm_zero]
    exact p
  rcases le_or_gt y 2 with q | q
  · have t := b y ⟨h,q⟩
    rw [abs_mul] at t
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _)
      (show 1 ≤ |2*y| from (show (1:ℝ)≤2*y by linarith).trans (le_abs_self _))).trans t
  rw [ramp_high_deriv q,norm_zero]
  exact p

theorem ramp_change :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |ramp x-ramp y| ≤ L * |x-y| := by
  obtain ⟨L,p,b⟩ := ramp_deriv_bound
  refine ⟨L,p,fun x y => ?_⟩
  have t := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=ramp) (C:=L) (fun z _ => ramp_smooth.differentiable (by simp) z)
    (fun z _ => b z) (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using t

#print axioms XuGap.MagneticGrid.Regularity.ramp_low_deriv
#print axioms XuGap.MagneticGrid.Regularity.ramp_high_deriv
#print axioms XuGap.MagneticGrid.Regularity.ramp_deriv_bound
#print axioms XuGap.MagneticGrid.Regularity.ramp_change

end XuGap.MagneticGrid.Regularity
