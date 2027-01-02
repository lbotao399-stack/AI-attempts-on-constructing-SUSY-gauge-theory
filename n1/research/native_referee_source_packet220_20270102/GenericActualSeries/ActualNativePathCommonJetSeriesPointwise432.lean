import ActualNativePathCommonJetSeries432
import ActualNativePathCommonJetPowerPointwise432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {I J Read:Type}
def actualNativePathLineSeries432(A:ℕ→ActualCountableColorPath I J Read)(c:ℕ→ℂ)
    (f:∀k,ActualNativePathLine432 (A k)):ActualNativePathLine432 (ActualCountableColorPath.series c A) :=
  fun i j p t=>c p.1 • f p.1 i j p.2 t

theorem actualNativePathLineSeriesC2_432(A:ℕ→ActualCountableColorPath I J Read)(c:ℕ→ℂ)
    (f:∀k,ActualNativePathLine432 (A k))(hf:∀k,actualNativePathLineC2_432 (A k) (f k)):
    actualNativePathLineC2_432 (ActualCountableColorPath.series c A) (actualNativePathLineSeries432 A c f):=by
  intro i j p a b
  simp only [actualNativePathLineSeries432,Matrix.smul_apply,smul_eq_mul]
  exact contDiff_const.mul (hf p.1 i j p.2 a b)

theorem actualNativePathCommonJetSeriesPointwise432(A:ℕ→ActualCountableColorPath I J Read)(c:ℕ→ℂ)
    (f:∀k,ActualNativePathLine432 (A k))(E:∀k,ActualNativeCommonPathJetEnvelope432 (A k))(t:ℝ)
    (h0:∀k i j p a b,‖f k i j p t a b‖≤(E k).e0 i j p a b)
    (h1:∀k i j p a b,‖(actualNativePathLineD1_432 (A k) (f k) t).coeff i j p a b‖≤(E k).e1 i j p a b)
    (h2:∀k i j p a b,‖(actualNativePathLineD2_432 (A k) (f k) t).coeff i j p a b‖≤(E k).e2 i j p a b)
    (i:I)(j:J)(p:(ActualCountableColorPath.series c A).Path i j)(a b:Fin 3):
    let V:=actualNativePathLineSeries432 A c f
    let C:=actualNativePathSeriesCommonEnvelope432 A c E
    ‖V i j p t a b‖≤C.e0 i j p a b ∧
    ‖(actualNativePathLineD1_432 (ActualCountableColorPath.series c A) V t).coeff i j p a b‖≤C.e1 i j p a b ∧
    ‖(actualNativePathLineD2_432 (ActualCountableColorPath.series c A) V t).coeff i j p a b‖≤C.e2 i j p a b:=by
  dsimp only [actualNativePathLineSeries432,actualNativePathSeriesCommonEnvelope432,
    actualNativePathLineD1_432,actualNativePathLineD2_432,actualNativePathWithCoeff432]
  simp only [Matrix.smul_apply,smul_eq_mul]
  constructor
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h0 _ _ _ _ _ _) (norm_nonneg _)
  constructor
  · rw [deriv_const_mul_field,norm_mul]
    exact mul_le_mul_of_nonneg_left (h1 _ _ _ _ _ _) (norm_nonneg _)
  · rw [iteratedDeriv_const_mul_field,norm_mul]
    exact mul_le_mul_of_nonneg_left (h2 _ _ _ _ _ _) (norm_nonneg _)

#print axioms actualNativePathLineSeriesC2_432
#print axioms actualNativePathCommonJetSeriesPointwise432
end
end Step17Source.Occupied.Marked
