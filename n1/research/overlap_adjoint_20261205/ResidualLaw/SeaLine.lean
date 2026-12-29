import ResidualLaw.SeaGaussian
import XuGap.SpectralBessel
import XuGap.PairRows

/-! Orientation of a physical signed line. The right test already
contains its complex conjugation. The inverse charge introduces
exactly the chirality sign. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
open scoped ComplexConjugate

omit [NeZero n] in
theorem sea_partner (l : Line n) :
    (-charge) *ᵥ partner l.row = l.sign • conjugated l.row := by
  have e : conjugated l.row ᵥ* charge = -l.sign • partner l.row := by
    rw [charge_factor,← Matrix.vecMul_vecMul,Matrix.vecMul_neg,Matrix.neg_vecMul,neg_smul]
    exact congrArg Neg.neg l.mate
  rw [← Matrix.vecMul_transpose,Matrix.transpose_neg,charge_transpose,neg_neg]
  have f : partner l.row = (-l.sign) • (conjugated l.row ᵥ* charge) := by
    rw [e,smul_smul,neg_mul_neg,l.square,one_smul]
  rw [f,Matrix.vecMul_smul,Matrix.vecMul_vecMul,charge_square,Matrix.vecMul_neg,
    Matrix.vecMul_one,neg_smul,smul_neg,neg_neg]

include h hm hm1 in
theorem sea_line_real (l : Line n) :
    rowMetric (l.row ᵥ* star (sea_K U m)) l.row = rowMetric (l.row ᵥ* sea_K U m) l.row := by
  have e := sea_K_chir β U h hm hm1
  have b : rowMetric (l.row ᵥ* (star (sea_K U m) * chir)) l.row =
      rowMetric (l.row ᵥ* (chir * sea_K U m)) l.row := by rw [e]
  have hs : l.sign ≠ 0 := by intro z; simpa [z] using l.square
  rw [← Matrix.vecMul_vecMul,← Matrix.vecMul_vecMul,← actual_chir_star,
    ← row_transport,actual_chir_star,l.chiral,Matrix.vecMul_smul,rowMetric_smul,
    ← rowMetric_flip,rowMetric_smul,map_mul,l.real,rowMetric_flip] at b
  exact mul_left_cancel₀ hs b

include h hm hm1 in
theorem sea_line_power (l : Line n) :
    rowMetric (l.row ᵥ* sea_K U m) l.row = (m:ℂ) * (rowPower (l.row ᵥ* sea_K U m) : ℂ) := by
  have a := congrArg (fun A : Op n => rowMetric (l.row ᵥ* A) l.row) (sea_hermitian β U h hm hm1)
  dsimp only at a
  have b (z : ℂ) (A : Op n) : l.row ᵥ* (z • A) = z • (l.row ᵥ* A) := by
    funext i
    exact dotProduct_smul z _ _
  have c (x y z : Test (Slot n)) : rowMetric (x+y) z = rowMetric x z + rowMetric y z :=
    add_dotProduct _ _ _
  rw [Matrix.vecMul_add,c,sea_line_real β U h hm hm1,b,rowMetric_smul,← row_gram,
    ← two_mul,mul_assoc] at a
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) a

include h hm hm1 in
theorem sea_line_value (l : Line n) :
    l.sign * ((l.row ᵥ* sea_covariance U m) ⬝ᵥ partner l.row) =
      (m:ℂ) * (rowPower (l.row ᵥ* sea_K U m) : ℂ) := by
  rw [sea_covariance,← Matrix.vecMul_vecMul,← Matrix.dotProduct_mulVec,sea_partner,
    dotProduct_smul,smul_eq_mul,← mul_assoc,l.square,one_mul]
  exact sea_line_power β U h hm hm1 l

include h hm hm1 in
theorem sea_line_measured (l : Line n) :
    l.sign * fieldKet U m (centered charge l.row (centered charge (partner l.row) 1)) =
      (((1-m)*m*rowPower (l.row ᵥ* sea_K U m):ℝ):ℂ) * vacuum U m := by
  rw [sea_center_pair β U h hm hm1,← mul_assoc,mul_left_comm l.sign,sea_line_value β U h hm hm1,
    Complex.ofReal_mul,Complex.ofReal_mul]
  simp only [mul_assoc]

#print axioms XuGap.sea_partner
#print axioms XuGap.sea_line_real
#print axioms XuGap.sea_line_power
#print axioms XuGap.sea_line_value
#print axioms XuGap.sea_line_measured
end XuGap
