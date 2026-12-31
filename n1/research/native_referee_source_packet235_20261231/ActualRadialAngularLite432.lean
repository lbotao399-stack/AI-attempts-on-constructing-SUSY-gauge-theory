import ActualRadialCutoffLite432
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The actual angular second moment of any integrable radial
weight in E4, using only measure-preserving coordinate reflections
and permutations. No abstract S³ probability is assumed. -/
namespace ActualRadialAngularLite432
open MeasureTheory Set ActualRadialIntegralLite432
open scoped BigOperators
noncomputable section

def E4.ofCoords (x : Fin 4→ℝ) : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm x

def signAt (i j : Fin 4) : ℝ := if i=j then -1 else 1

def flipCoord (i : Fin 4) : E4≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := {
    toFun := fun x=>E4.ofCoords (fun j=>signAt i j*x j)
    invFun := fun x=>E4.ofCoords (fun j=>signAt i j*x j)
    map_add' := by intro x y; ext j; simp [E4.ofCoords,mul_add]
    map_smul' := by intro c x; ext j; simp [E4.ofCoords,mul_comm,mul_assoc]
    left_inv := by intro x; ext j; by_cases h:i=j <;> simp [E4.ofCoords,signAt,h]
    right_inv := by intro x; ext j; by_cases h:i=j <;> simp [E4.ofCoords,signAt,h] }
  norm_map' := by
    intro x
    simp only [EuclideanSpace.norm_eq,E4.ofCoords,ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h:i=j <;> simp [signAt,h]

def permCoord (σ : Equiv.Perm (Fin 4)) : E4≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := {
    toFun := fun x=>E4.ofCoords (fun j=>x (σ j))
    invFun := fun x=>E4.ofCoords (fun j=>x (σ.symm j))
    map_add' := by intro x y; ext j; rfl
    map_smul' := by intro c x; ext j; rfl
    left_inv := by intro x; ext j; simp [E4.ofCoords]
    right_inv := by intro x; ext j; simp [E4.ofCoords] }
  norm_map' := by
    intro x
    simp only [EuclideanSpace.norm_eq,E4.ofCoords,ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    exact Equiv.sum_comp σ (fun j=>‖x j‖^2)

def unitCoord (x : E4) (i : Fin 4) : ℝ := x i/‖x‖

theorem unitCoord_measurable (i : Fin 4) : Measurable (fun x:E4=>unitCoord x i) := by
  unfold unitCoord
  fun_prop

theorem unitCoord_sq_sum (x : E4) (hx : x≠0) : ∑ i:Fin 4,(unitCoord x i)^2=1 := by
  unfold unitCoord
  simp_rw [div_pow,←Finset.sum_div]
  have h : ‖x‖^2=∑ i:Fin 4,(x i)^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs,sq_abs]
  rw [←h,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

theorem unitCoord_bound (x : E4) (i : Fin 4) : ‖unitCoord x i‖≤1 := by
  by_cases hx:x=0
  · simp [unitCoord,hx]
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun j:Fin 4=>(unitCoord x j)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  rw [unitCoord_sq_sum x hx] at h
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

def angularMoment (w : ℝ→ℝ) (i j : Fin 4) : ℝ :=
  ∫ x:E4,w ‖x‖*unitCoord x i*unitCoord x j

theorem angular_integrable (w : ℝ→ℝ) (hw : Integrable (fun x:E4=>w ‖x‖))
    (i j : Fin 4) : Integrable (fun x:E4=>w ‖x‖*unitCoord x i*unitCoord x j) := by
  apply hw.mono'
  · exact (hw.aestronglyMeasurable.mul (unitCoord_measurable i).aestronglyMeasurable).mul
      (unitCoord_measurable j).aestronglyMeasurable
  · filter_upwards [] with x
    simp only [norm_mul]
    exact le_trans (mul_le_of_le_one_right (by positivity) (unitCoord_bound x j))
      (mul_le_of_le_one_right (norm_nonneg _) (unitCoord_bound x i))

theorem angular_cross_zero (w : ℝ→ℝ) (i j : Fin 4) (hij : i≠j) :
    angularMoment w i j=0 := by
  let A := flipCoord i
  let f := fun x:E4=>w ‖x‖*unitCoord x i*unitCoord x j
  have h := A.measurePreserving.integral_comp A.toMeasurableEquiv.measurableEmbedding f
  have he : (fun x:E4=>f (A x))=fun x=>-f x := by
    funext x
    unfold f unitCoord
    rw [A.norm_map]
    simp [A,flipCoord,E4.ofCoords,signAt,hij]
  rw [he,integral_neg] at h
  unfold angularMoment
  change -angularMoment w i j=angularMoment w i j at h
  linarith

theorem angular_diag_eq (w : ℝ→ℝ) (i j : Fin 4) :
    angularMoment w i i=angularMoment w j j := by
  let A:=permCoord (Equiv.swap i j)
  let f:=fun x:E4=>w ‖x‖*unitCoord x i*unitCoord x i
  have h:=A.measurePreserving.integral_comp A.toMeasurableEquiv.measurableEmbedding f
  have he : (fun x:E4=>f (A x))=fun x=>w ‖x‖*unitCoord x j*unitCoord x j := by
    funext x
    unfold f unitCoord
    rw [A.norm_map]
    simp [A,permCoord,E4.ofCoords,Equiv.swap_apply_left]
  rw [he] at h
  exact h.symm

theorem angular_diag_value (w : ℝ→ℝ) (hw : Integrable (fun x:E4=>w ‖x‖))
    (i : Fin 4) : angularMoment w i i=(∫ x:E4,w ‖x‖)/4 := by
  have hsum : (∑ j:Fin 4,angularMoment w j j)=∫ x:E4,w ‖x‖ := by
    unfold angularMoment
    rw [←integral_finset_sum _ (fun j _=>angular_integrable w hw j j)]
    apply integral_congr_ae
    filter_upwards [ae_ne (0:E4)] with x hx
    simp_rw [←mul_assoc,←pow_two]
    rw [←Finset.mul_sum,unitCoord_sq_sum x hx,mul_one]
  simp_rw [angular_diag_eq w _ i] at hsum
  rw [Fin.sum_univ_four] at hsum
  linarith

theorem angular_second_moment (w : ℝ→ℝ) (hw : Integrable (fun x:E4=>w ‖x‖))
    (i j : Fin 4) :
    angularMoment w i j=if i=j then (∫ x:E4,w ‖x‖)/4 else 0 := by
  by_cases h:i=j
  · subst j
    simp [angular_diag_value w hw]
  · simp [h,angular_cross_zero w i j h]

end
end ActualRadialAngularLite432

#print axioms ActualRadialAngularLite432.angular_second_moment

namespace ActualRadialAngularLite432
open MeasureTheory Set Function ActualRadialIntegralLite432
noncomputable section

theorem actual_cutoff_second_moment
    (χ : ℝ→ℝ) (hχ : ContDiff ℝ 1 χ) {a b : ℝ} (ha : 0<a) (hab : a<b)
    (hs : Function.support (deriv χ)⊆Ioc a b) (h1 : χ a=1) (h0 : χ b=0)
    (i j : Fin 4) :
    angularMoment (cutoffWeight χ) i j=if i=j then -(Real.pi^2/2) else 0 := by
  rw [angular_second_moment _ (cutoff_radial_integrable χ hχ ha hs),
    cutoff_radial_integral χ hχ ha hab hs h1 h0]
  split <;> ring

end
end ActualRadialAngularLite432

#print axioms ActualRadialAngularLite432.actual_cutoff_second_moment
