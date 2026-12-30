import Paper.Chiral
import MatrixContact

/-! Actual native source contact on the frozen author definitions. -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

lemma chiralRotation_zero_contact : chiralRotation cut U 0 = 1 := by
  simp [chiralRotation]

lemma chiralRotation_entry_deriv_contact (p q : Component N) :
    HasDerivAt (fun t : ℝ => chiralRotation cut U t p q)
      ((Complex.I • chiralGenerator cut U) p q) 0 := by
  exact PaperContactDonor.axial_rotation_entry_deriv_zero (chiralGenerator cut U) p q

def sourceContact (J : FieldOp N) : ℂ :=
  PaperContactDonor.normalizedDifferential (pairs N) (onSpin chargeConj)
    (onSpin chargeConj * overlap cut U + J)
    ((chiralGenerator cut U)ᵀ * J + J * chiralGenerator cut U)

lemma sourcePath_deriv_contact (J : FieldOp N) (p q : Component N) :
    HasDerivAt
      (fun t : ℝ => (onSpin chargeConj * overlap cut U +
        (chiralRotation cut U t)ᵀ * J * chiralRotation cut U t : FieldOp N) p q)
      ((Complex.I • ((chiralGenerator cut U)ᵀ * J + J * chiralGenerator cut U)) p q) 0 := by
  let R := chiralRotation cut U
  let K : FieldOp N := Complex.I • chiralGenerator cut U
  have hR := chiralRotation_entry_deriv_contact cut U
  have hT : ∀ i j : Component N, HasDerivAt (fun t : ℝ => (R t)ᵀ i j) (Kᵀ i j) 0 :=
    fun i j => hR j i
  have hJ : ∀ i j : Component N, HasDerivAt (fun _ : ℝ => J i j) 0 0 :=
    fun i j => hasDerivAt_const 0 (J i j)
  have h1 := fun i j => PaperContactDonor.entry_mul_deriv
    (fun t => (R t)ᵀ) (fun _ => J) Kᵀ 0 0 hT hJ i j
  have h1' : ∀ i j : Component N,
      HasDerivAt (fun t : ℝ => ((R t)ᵀ * J) i j) ((Kᵀ * J) i j) 0 := by
    intro i j
    simpa using h1 i j
  have h2 := PaperContactDonor.entry_mul_deriv (fun t => (R t)ᵀ * J) R
      (Kᵀ * J) K 0 h1' hR p q
  have h3 : HasDerivAt (fun t : ℝ => ((R t)ᵀ * J * R t) p q)
      ((Kᵀ * J + J * K) p q) 0 := by
    simpa [R, chiralRotation_zero_contact] using h2
  have h4 := h3.const_add ((onSpin chargeConj * overlap cut U : FieldOp N) p q)
  have he : Kᵀ * J + J * K =
      Complex.I • ((chiralGenerator cut U)ᵀ * J + J * chiralGenerator cut U) := by
    simp [K, Matrix.transpose_smul, smul_add]
  rw [he] at h4
  exact h4

theorem sourceContact_axial (h : Regular U) (J : FieldOp N) :
    sourceContact cut U J = latticeIndex cut U * gluinoIntegral cut U 0 J := by
  let C : FieldOp N := onSpin chargeConj
  let M : ℝ → FieldOp N := fun t => C * overlap cut U +
    (chiralRotation cut U t)ᵀ * J * chiralRotation cut U t
  let E : FieldOp N := (chiralGenerator cut U)ᵀ * J + J * chiralGenerator cut U
  have hz : massive cut U 0 = overlap cut U := by simp [massive]
  have heq (t : ℝ) :
      PaperContactDonor.normalizedPfaffian (pairs N) C (M t) =
      gluinoIntegral cut U 0 ((chiralRotation cut U t)ᵀ * J * chiralRotation cut U t) := by
    unfold PaperContactDonor.normalizedPfaffian gluinoIntegral
    rw [hz]
    rfl
  have hr : PaperContactDonor.normalizedPfaffian (pairs N) C (M 0) =
      gluinoIntegral cut U 0 J := by
    rw [heq]
    simp [chiralRotation_zero_contact]
  have hp (t : ℝ) :
      PaperContactDonor.normalizedPfaffian (pairs N) C (M t) =
      Complex.exp (Complex.I * (t : ℂ) * latticeIndex cut U) *
        PaperContactDonor.normalizedPfaffian (pairs N) C (M 0) := by
    rw [heq, hr]
    exact chiral_identity cut U h t J
  have hx := PaperContactDonor.axial_contact_of_phase (pairs N) C M E
    (latticeIndex cut U) (sourcePath_deriv_contact cut U J) hp
  rw [hr] at hx
  unfold sourceContact
  simpa [M, E, C, chiralRotation_zero_contact] using hx

end
#print axioms sourceContact
#print axioms chiralRotation_entry_deriv_contact
#print axioms sourcePath_deriv_contact
#print axioms sourceContact_axial
end Paper

