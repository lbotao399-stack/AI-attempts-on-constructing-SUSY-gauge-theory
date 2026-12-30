import CanonicalOSFlow
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite weighted average of the SAME reconstructed OS semigroup.
Strong continuity suffices: integrate each vector orbit, never assert
norm continuity of the operator-valued semigroup. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace Interval ComplexConjugate
open Filter Set MeasureTheory Paper.CanonicalOS
namespace Step19Prep.Generator
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

def eOrbit (x : S.H) (t : ℝ) : S.H := F.E t.toNNReal x

theorem eOrbit_continuous (x : S.H) : Continuous (eOrbit F x) :=
  (F.time_strong x).comp continuous_real_toNNReal

@[simp] theorem eOrbit_zero (x : S.H) : eOrbit F x 0=x := by
  simp [eOrbit,F.time_zero]

theorem eOrbit_contract (x : S.H) (t : ℝ) : ‖eOrbit F x t‖≤‖x‖ :=
  ((F.E t.toNNReal).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (F.time_norm _))

/-- Extend the orbit continuously to real times by the zero-time value on
negative times, then multiply by exp(-t). Only the actual nonnegative
orbit is used in the generator. -/
def weightedOrbit (x : S.H) (t : ℝ) : S.H :=
  Real.exp (-t) • eOrbit F x t

theorem weightedOrbit_continuous (x : S.H) : Continuous (weightedOrbit F x) :=
  (Real.continuous_exp.comp continuous_id.neg).smul (eOrbit_continuous F x)

theorem weightedOrbit_integrable (x : S.H) (a b : ℝ) :
    IntervalIntegrable (weightedOrbit F x) volume a b :=
  (weightedOrbit_continuous F x).intervalIntegrable _ _

theorem weightedOrbit_add (x y : S.H) (t : ℝ) :
    weightedOrbit F (x+y) t=weightedOrbit F x t+weightedOrbit F y t := by
  simp [weightedOrbit,eOrbit,smul_add]

theorem weightedOrbit_smul (c : ℂ) (x : S.H) (t : ℝ) :
    weightedOrbit F (c • x) t=c • weightedOrbit F x t := by
  simp only [weightedOrbit,eOrbit,map_smul]
  rw [smul_comm]

theorem weightedOrbit_norm_bound (x : S.H) {t : ℝ} (ht : 0≤t) :
    ‖weightedOrbit F x t‖≤‖x‖ := by
  rw [weightedOrbit,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (eOrbit_contract F x t) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)))

/-- A = ∫₀¹ exp(-t) E(t) dt is the bounded vector-orbit integral. -/
def averageLinear : S.H →ₗ[ℂ] S.H where
  toFun x := ∫ t in (0:ℝ)..1,weightedOrbit F x t
  map_add' x y := by
    simp_rw [weightedOrbit_add]
    exact intervalIntegral.integral_add (weightedOrbit_integrable F x _ _)
      (weightedOrbit_integrable F y _ _)
  map_smul' c x := by
    simp_rw [weightedOrbit_smul]
    exact intervalIntegral.integral_smul c _

theorem averageLinear_bound (x : S.H) : ‖averageLinear F x‖≤1*‖x‖ := by
  change ‖∫ t in (0:ℝ)..1,weightedOrbit F x t‖≤_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (C:=‖x‖) (f:=weightedOrbit F x) (fun t ht=>by
      rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      exact weightedOrbit_norm_bound F x ht.1.le)
  simpa using h

def average : S.H →L[ℂ] S.H :=
  (averageLinear F).mkContinuous 1 (averageLinear_bound F)

@[simp] theorem average_apply (x : S.H) :
    average F x=∫ t in (0:ℝ)..1,weightedOrbit F x t := rfl

theorem average_norm : ‖average F‖≤1 := by
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- The weighted orbit commutes with the same bounded time/space
translations, allowing the operator to be passed through its vector
integral. -/
theorem weightedOrbit_time_comm (t : ℝ≥0) (x : S.H) (r : ℝ) :
    weightedOrbit F (F.E t x) r=F.E t (weightedOrbit F x r) := by
  simp only [weightedOrbit,eOrbit,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]
  rw [← ContinuousLinearMap.comp_apply,←F.time_add,add_comm r.toNNReal t,F.time_add,
    ContinuousLinearMap.comp_apply]

theorem weightedOrbit_space_comm (v : V) (x : S.H) (r : ℝ) :
    weightedOrbit F (F.U v x) r=F.U v (weightedOrbit F x r) := by
  simp only [weightedOrbit,eOrbit,RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]
  rw [←ContinuousLinearMap.comp_apply,F.commute,ContinuousLinearMap.comp_apply]

theorem average_time_comm (t : ℝ≥0) (x : S.H) :
    average F (F.E t x)=F.E t (average F x) := by
  rw [average_apply,average_apply]
  simp_rw [weightedOrbit_time_comm]
  exact (F.E t).intervalIntegral_comp_comm (weightedOrbit_integrable F x _ _)

theorem average_space_comm (v : V) (x : S.H) :
    average F (F.U v x)=F.U v (average F x) := by
  rw [average_apply,average_apply]
  simp_rw [weightedOrbit_space_comm]
  exact (F.U v).intervalIntegral_comp_comm (weightedOrbit_integrable F x _ _)

/-- The weighted average inherits selfadjointness from the actual E(t). -/
theorem weightedOrbit_inner_symm (x y : S.H) (t : ℝ) :
    inner ℂ (weightedOrbit F x t) y=inner ℂ x (weightedOrbit F y t) := by
  simp only [weightedOrbit,eOrbit,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_left,inner_smul_real_right]
  rw [← ContinuousLinearMap.adjoint_inner_right,F.time_adjoint]

theorem average_inner_right (x y : S.H) :
    inner ℂ x (average F y)=∫ t in (0:ℝ)..1,inner ℂ x (weightedOrbit F y t) := by
  rw [average_apply]
  exact ((innerSL ℂ x).intervalIntegral_comp_comm (weightedOrbit_integrable F y _ _)).symm

theorem average_inner_symm (x y : S.H) :
    inner ℂ (average F x) y=inner ℂ x (average F y) := by
  calc
    _ = conj (inner ℂ y (average F x)) := (inner_conj_symm _ _).symm
    _ = conj (∫ t in (0:ℝ)..1,inner ℂ y (weightedOrbit F x t)) :=
      congrArg conj (average_inner_right F y x)
    _ = ∫ t in (0:ℝ)..1,conj (inner ℂ y (weightedOrbit F x t)) :=
      intervalIntegral.intervalIntegral_conj.symm
    _ = ∫ t in (0:ℝ)..1,inner ℂ (weightedOrbit F x t) y := by simp_rw [inner_conj_symm]
    _ = ∫ t in (0:ℝ)..1,inner ℂ x (weightedOrbit F y t) := by simp_rw [weightedOrbit_inner_symm]
    _ = _ := (average_inner_right F x y).symm

theorem average_adjoint : (average F).adjoint=average F := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,average_inner_symm]

/-- The exact edge difference B=I−exp(−1) E(1) has a bounded inverse,
since the subtracted term has norm strictly less than one. -/
def edge : S.H →L[ℂ] S.H :=
  ContinuousLinearMap.id ℂ S.H - Real.exp (-1) • F.E 1

theorem edge_isUnit : IsUnit (edge F) := by
  unfold edge
  change IsUnit (1-Real.exp (-1) • F.E 1)
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) (F.time_norm _))
    (Real.exp_lt_one_iff.mpr (by norm_num))

@[simp] theorem edge_apply (x : S.H) :
    edge F x=x-Real.exp (-1) • F.E 1 x := rfl

end Step19Prep.Generator
