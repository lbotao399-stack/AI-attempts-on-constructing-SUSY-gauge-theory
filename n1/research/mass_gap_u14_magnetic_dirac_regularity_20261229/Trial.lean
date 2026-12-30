import Regularity.Clifford
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Compact smooth spinors on the covering space and their real integral pairing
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


def trials : Submodule ℝ (Vec → Fiber) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := fun a b => ⟨a.1.add b.1,a.2.add b.2⟩
  smul_mem' := fun r _ a => ⟨a.1.const_smul r,a.2.comp_left (g:=fun x => r • x) (smul_zero _)⟩

abbrev Trial := ↥trials

theorem Trial.smooth (u : Trial) : ContDiff ℝ ∞ u.val := u.property.1

theorem Trial.support (u : Trial) : HasCompactSupport u.val := u.property.2

theorem Trial.diff (u : Trial) : Differentiable ℝ u.val :=
  (contDiff_infty_iff_fderiv.mp u.smooth).1

def atPoint (x : Vec) : Trial →ₗ[ℝ] Fiber where
  toFun u := u.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trial_ext {u v : Trial} (h : ∀ x, atPoint x u = atPoint x v) : u = v :=
  Subtype.ext (funext h)

theorem integrable_inner (u v : Trial) :
    Integrable (fun x => ⟪u.val x,v.val x⟫_ℝ) volume := by
  apply (u.smooth.continuous.inner v.smooth.continuous).integrable_of_hasCompactSupport
  apply u.support.mono
  intro x h
  exact fun d => h (by simp only [d,inner_zero_left])

def form : Trial →ₗ[ℝ] Trial →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v : Trial => ∫ x, ⟪u.val x,v.val x⟫_ℝ)
    (by
      intro u v w
      convert integral_add (integrable_inner u w) (integrable_inner v w) using 1
      apply integral_congr_ae
      filter_upwards with x
      exact inner_add_left _ _ _)
    (by
      intro t u w
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,real_inner_smul_left,
        integral_const_mul,smul_eq_mul])
    (by
      intro u v w
      convert integral_add (integrable_inner u v) (integrable_inner u w) using 1
      apply integral_congr_ae
      filter_upwards with x
      exact inner_add_right _ _ _)
    (by
      intro t u w
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,real_inner_smul_right,
        integral_const_mul,smul_eq_mul])

theorem form_eq (u v : Trial) : form u v = ∫ x, ⟪u.val x,v.val x⟫_ℝ := rfl

theorem form_symm (u v : Trial) : form u v = form v u := by
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_comm _ _

theorem form_self (v : Trial) : form v v = ∫ x, ‖v.val x‖^2 := by
  simp only [form_eq,real_inner_self_eq_norm_sq]

theorem form_pos (v : Trial) : 0 ≤ form v v := by
  rw [form_self]
  exact integral_nonneg fun _ => sq_nonneg _

theorem integrable_self (v : Trial) : Integrable (fun x => ‖v.val x‖^2) volume := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_inner v v

#print axioms XuGap.MagneticGrid.Regularity.trials
#print axioms XuGap.MagneticGrid.Regularity.Trial
#print axioms XuGap.MagneticGrid.Regularity.Trial.smooth
#print axioms XuGap.MagneticGrid.Regularity.Trial.support
#print axioms XuGap.MagneticGrid.Regularity.Trial.diff
#print axioms XuGap.MagneticGrid.Regularity.atPoint
#print axioms XuGap.MagneticGrid.Regularity.trial_ext
#print axioms XuGap.MagneticGrid.Regularity.integrable_inner
#print axioms XuGap.MagneticGrid.Regularity.form
#print axioms XuGap.MagneticGrid.Regularity.form_eq
#print axioms XuGap.MagneticGrid.Regularity.form_symm
#print axioms XuGap.MagneticGrid.Regularity.form_self
#print axioms XuGap.MagneticGrid.Regularity.form_pos
#print axioms XuGap.MagneticGrid.Regularity.integrable_self

end XuGap.MagneticGrid.Regularity
