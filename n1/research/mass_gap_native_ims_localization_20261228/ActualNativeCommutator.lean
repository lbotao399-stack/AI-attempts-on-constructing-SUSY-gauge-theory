import XuGap.NativeSchurRowCol947
namespace XuGap.ActualNativeCommutator
noncomputable section
open scoped BigOperators
open XuGap.NativeSchurRowCol947
variable {I J V:Type*} [Fintype I] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem commutator_energy (χ:J→I→ℝ) (d:I→I→ℝ) (_hd:∀ x y,0≤d x y)
    (K:I→I→V→L[ℝ]V) (u:I→V)
    (Lχ : ℝ) (MK : ℝ) (hl : (0:ℝ) ≤ Lχ) (hm : (0:ℝ) ≤ MK)
    (hχ:∀ j x y,abs (χ j y-χ j x)≤Lχ*d x y)
    (hrow : ∀ x : I, (∑ y : I, d x y * ‖K x y‖) ≤ MK)
    (hcol : ∀ y : I, (∑ x : I, d x y * ‖K x y‖) ≤ MK) :
    ∑ j:J,∑ x:I,‖∑ y:I,(χ j y-χ j x) • K x y (u y)‖^2≤
      (Fintype.card J:ℝ)*(Lχ*MK)^2*∑ x:I,‖u x‖^2 := by
  let C (j:J) (x y:I) := (χ j y-χ j x) • K x y
  have hb (j:J) (x y:I) : ‖C j x y‖≤Lχ*(d x y*‖K x y‖):=by
    unfold C
    calc
      _ ≤ ‖χ j y-χ j x‖*‖K x y‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ _ := by rw [Real.norm_eq_abs,←mul_assoc]; exact mul_le_mul_of_nonneg_right (hχ j x y) (norm_nonneg _)
  have hr (j:J) (x:I) : ∑ y:I,‖C j x y‖≤Lχ*MK := by
    calc
      _≤∑ y:I,Lχ*(d x y*‖K x y‖):=Finset.sum_le_sum fun y _=>hb j x y
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow x) hl
  have hc (j:J) (y:I) : ∑ x:I,‖C j x y‖≤Lχ*MK := by
    calc
      _≤∑ x:I,Lχ*(d x y*‖K x y‖):=Finset.sum_le_sum fun x _=>hb j x y
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hcol y) hl
  calc
    _≤∑ j:J,(Lχ*MK)^2*∑ x:I,‖u x‖^2:=Finset.sum_le_sum fun j _=>
      block_schur_energy (C j) u _ (mul_nonneg hl hm) (hr j) (hc j)
    _=_:=by simp; ring

#print axioms commutator_energy
end
end XuGap.ActualNativeCommutator
