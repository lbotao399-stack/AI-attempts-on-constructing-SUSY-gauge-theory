import ChargeLimit.JacobiSection
import ChargeLimit.MinorHadamard

/-! Unitary change of generators transports the scaled inverse by the
dual congruence. No reality or orthogonality of the input vectors is required. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Jacobi
open Minor
variable {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ} {l : List n}

variable {G R : FieldOp N} {b : ℝ}

lemma pull_inverse {U : FieldOp N} (hu : U * star U = 1) (hr : ‖R‖ ≤ 1)
    {s : ℂ} (he : G * R = s • (1 : FieldOp N)) :
    ∃ B, ‖B‖ ≤ 1 ∧ (Uᵀ * G * U) * B = s • (1 : FieldOp N) := by
  have h₁ := unit_transpose hu
  have h₂ := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr h₁)
  refine ⟨star U * R * star (Uᵀ),?_,?_⟩
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [norm_star,norm_of_unitary h₁,mul_one]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rwa [norm_of_unitary (show star (star U) * star U = 1 by rwa [star_star]),one_mul]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ U,hu,Matrix.mul_one,
    Matrix.mul_assoc _ G,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,h₂]

theorem blade_bound (ha : Gᵀ = -G) (h : ‖G‖ ≤ 1) (hb : 0 ≤ b) (hg : ‖G.det‖ ≤ b^2)
    (hr : ‖R‖ ≤ 1) (e : G * R = (↑(t^2:ℝ):ℂ) • (1 : FieldOp N))
    (B : Frame N) (l : List (Component N)) :
    t ^ l.length * ‖value G (blade B l)‖ ≤ b := by
  let U := unit B
  have hu : U * star U = 1 := unit_orthogonal B
  have hR : star (star U) * star U = 1 := by rwa [star_star]
  have hR' : star U * star (star U) = 1 := by
    rw [star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr hu)
  obtain ⟨ha',_⟩ := pullback ha h hR hR'
  obtain ⟨S,hS,hs⟩ := pull_inverse hR' hr e
  have hg' : ‖((star U)ᵀ * G * star U).det‖ ≤ b^2 := by
    rwa [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,norm_mul,norm_mul,
      unit_det hR,one_mul,mul_one]
  have he := berezin_subst (star U) (gaussianOn G * Paper.subst U (word l))
  rw [map_mul,gaussian_subst,Paper.subst_comp,hu,Paper.subst_one] at he
  have hv := word_bound ha' hb hg' hS hs l
  change _ * ‖berezinOn (gaussianOn _ * word l) / massIntegral N‖ ≤ b at hv
  rw [he,mul_div_assoc,norm_mul,unit_det hR,one_mul] at hv
  exact hv

end ChargeLimit.Jacobi
