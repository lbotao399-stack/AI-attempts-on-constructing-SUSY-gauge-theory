import ChargeLimit.TwistedTrace
import Paper.Average

/-! The two-copy Gaussian is the article's sheared fiber. At zero
physical Gaussian matrix, its pairings read off the full partial
integral, including the orientation sign on odd terms. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Finite
variable {N : ℕ+}

def partition (N : ℕ+) : ℂ :=
  body (partialIntegral (Paper.subst first (gaussianOn (-onSpin (N:=N) chargeConj))))

lemma partition_ne (N : ℕ+) : partition N ≠ 0 :=
  gaussian_ne field_unit charge_transpose

def eval (B : FieldOp N) : Double N →ₗ[ℂ] ℂ :=
  berezinOn ∘ₗ LinearMap.mulLeft ℂ
    (gaussianOn (fromBlocks (-onSpin chargeConj) 0 0 B))

lemma shifted_shear (X : Grassmann N) :
    Paper.subst shear (Paper.subst first X) = shiftedField N X := by
  rw [subst_comp]
  simp [shear,first,fromCols_mul_fromBlocks,shiftedField]

lemma eval_shifted (cut : Lattice N) (U : GaugeField N) (X : Grassmann N) :
    eval (onSpin chargeConj * overlap cut U) (shiftedField N X) = fiber cut U X := by
  rw [← shifted_shear]
  exact berezin_change (shear_kernel cut U) shear_det (Paper.subst first X)

lemma gaussian_zero (N : ℕ+) : gaussianOn (0 : FieldOp N) = 1 := by
  have he : form (0 : FieldOp N) = 0 := by simp [form]
  rw [gaussianOn,he,Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow hi,smul_zero]
  simp

lemma eval_zero (Y : Double N) :
    eval (0 : FieldOp N) Y =
      berezinOn (Paper.subst first (gaussianOn (-onSpin chargeConj)) * Y) := by
  unfold eval
  rw [gaussian_blocks,gaussian_zero,map_one,mul_one]
  rfl

theorem dual_average (X Y : Grassmann N) :
    berezin (rawAverage X * Y) =
      eval (0 : FieldOp N) (shiftedField N X * physical N (flip N Y)) := by
  rw [eval_zero,raw_apply,shifted_shear,← mul_assoc]
  change berezinOn (partialIntegral _ * Y) = berezinOn (_ * physical N (flip N Y))
  rw [← partial_spec]
  change berezinOn (physical N Y * _) = _
  rw [trace_move (even_double N),involution_physical]

end ChargeLimit.Finite
