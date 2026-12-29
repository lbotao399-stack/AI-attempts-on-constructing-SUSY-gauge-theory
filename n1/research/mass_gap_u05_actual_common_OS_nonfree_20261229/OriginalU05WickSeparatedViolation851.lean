import XuGap.OriginalU05WickActualTwoScale851
import XuGap.OriginalU05WickExteriorTrace851
open Matrix Filter Topology
namespace XuGap.NativeSchwartz
noncomputable section
theorem originalU05WickDiagMul851 (a b : ℂ) :
    originalU05WickDiagonal851 a * originalU05WickDiagonal851 b =
      originalU05WickDiagonal851 (a*b) := by
  unfold originalU05WickDiagonal851
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases h' : i.val < 2 <;> simp [Matrix.diagonal,h']
  · simp [Matrix.diagonal,h]
theorem originalU05WickDiagDet851 (a : ℂ) :
    (originalU05WickDiagonal851 a).det = a^2 := by
  unfold originalU05WickDiagonal851
  rw [Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]
  ring
theorem originalU05WickSeparatedViolation851
    (S R S' R' D : ℕ → Matrix (Fin 6) (Fin 6) ℂ)
    (M M' : Matrix (Fin 6) (Fin 6) ℂ)
    (hS : Tendsto S atTop (𝓝 M)) (hR : Tendsto R atTop (𝓝 M))
    (hS' : Tendsto S' atTop (𝓝 M')) (hR' : Tendsto R' atTop (𝓝 M'))
    (hD : Tendsto D atTop (𝓝 (originalU05WickDiagonal851 (1/2))))
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hComm : M*originalU05WickDiagonal851 (1/2) = originalU05WickDiagonal851 (1/2)*M)
    (hComm' : M'*originalU05WickDiagonal851 (1/2) = originalU05WickDiagonal851 (1/2)*M') :
    ∀ᶠ k in atTop,
      originalU05WickDefect851 (D k*S k*D k*(R k)⁻¹) ≠ 0 ∧
      originalU05WickDefect851 ((D k*S k*D k*(R k)⁻¹)*(D k*S' k*D k*(R' k)⁻¹)) ≠ 0 := by
  have hOne := originalU05WickNormalizedRatioLimit851 S R D M
      (originalU05WickDiagonal851 (1/2)) hS hR hD hM hComm
  have hTwo := originalU05WickBothDistancesLimit851 S R S' R' D M M'
      (originalU05WickDiagonal851 (1/2)) hS hR hS' hR' hD hM hM' hComm hComm'
  rw [originalU05WickDiagMul851,show (1/2:ℂ)*(1/2)=1/4 by norm_num] at hOne
  simp only [originalU05WickDiagMul851] at hTwo
  rw [show (1/2:ℂ)*(1/2)*(1/2*(1/2))=1/16 by norm_num] at hTwo
  have h1 := originalU05WickLimitViolation851 _ _ (by rw [originalU05WickDiagDet851]; norm_num)
      (by rw [originalU05WickTwoDistances851.1];norm_num) hOne
  have h2 := originalU05WickLimitViolation851 _ _ (by rw [originalU05WickDiagDet851]; norm_num)
      (by rw [originalU05WickTwoDistances851.2];norm_num) hTwo
  filter_upwards [h1,h2] with k hk hk'
  exact ⟨hk.2,hk'.2⟩
#print axioms originalU05WickDiagMul851
#print axioms originalU05WickDiagDet851
#print axioms originalU05WickSeparatedViolation851
end
end XuGap.NativeSchwartz
