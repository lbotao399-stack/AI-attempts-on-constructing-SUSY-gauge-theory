import SeaRows.Chirality
import SeaRows.Cells

/-! Transporting the second source through the original charge form.
The transpose keeps its sign and the two ends carry the same entire projection. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

open ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open ActualU1WilsonFrameU01

theorem spin_star : star (J (n:=n)) = -J := by
  have realJ : (J (n:=n)).map star = J := by
    ext ⟨x,a,c⟩ ⟨y,b,d⟩
    unfold J liftSpin
    simp only [Matrix.map_apply]
    split
    · fin_cases a <;> fin_cases b <;> simp [spinJ]
    · simp
  change ((J (n:=n)).map star)ᵀ = -J
  rw [realJ,J_transpose]

theorem charge_star : star (charge (n:=n)) = -charge := by
  rw [charge_eq,star_mul,star_neg,spin_star,neg_neg,actual_chir_star,
    chir_J_commute,neg_mul,neg_neg]

theorem charge_square : charge (n:=n) * charge = -1 := by
  rw [charge_eq,neg_mul,neg_mul_neg,mul_assoc,← mul_assoc chir J,
    chir_J_commute,mul_assoc J chir,actual_chir_sq,mul_one,J_square]

theorem charge_inverse : star (-charge (n:=n)) * -charge = 1 := by
  rw [star_neg,charge_star,neg_neg,mul_neg,charge_square,neg_neg]

theorem partner : (-charge (n:=n)) * Jᵀ = chir := by
  rw [charge_eq,neg_mul J chir,neg_neg,J_transpose,mul_neg,mul_assoc,chir_J_commute,
    ← mul_assoc,J_square,neg_mul,one_mul,neg_neg]

theorem skew_matrix {A : Op n} (hC : Aᵀ * charge = charge * A) :
    (A * -charge)ᵀ = -(A * -charge) := by
  have t : charge * Aᵀ = A * charge := by
    have q := congrArg (fun Z : Op n => charge * Z * charge) hC
    dsimp only at q
    rw [← mul_assoc charge charge,charge_square,neg_mul,one_mul,
      ← mul_assoc charge Aᵀ, mul_assoc (charge * Aᵀ),charge_square,mul_neg,mul_one,
      neg_mul] at q
    exact neg_inj.mp q
  rw [Matrix.transpose_mul,Matrix.transpose_neg,charge_transpose,neg_neg,t,mul_neg,neg_neg]

include h in
theorem ends_transport (c : ℝ) (A : Op n) :
    A * -charge * (heightProjection U c)ᵀ = A * heightProjection U c * -charge := by
  have e : (heightProjection U c)ᵀ * charge = charge * heightProjection U c :=
    energy_mask_charge_transpose β U h.1 _
  have t := skew_matrix e
  rw [Matrix.transpose_mul,Matrix.transpose_neg,charge_transpose,neg_neg,mul_neg,neg_neg] at t
  rw [mul_assoc,neg_mul,t,mul_neg,← mul_assoc,mul_neg]

include h in
theorem equal_ends (c : ℝ) {A : Op n} (ha : Commute (inverseEnergy U) A) :
    heightProjection U c * A * -charge * (heightProjection U c)ᵀ =
      heightProjection U c * A * -charge := by
  rw [ends_transport h,mul_assoc (heightProjection U c) A,← (height_commutes ha c).eq,
    ← mul_assoc,height_idem]

include h in
theorem mixed_ends {c d : ℝ} (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
    (hne : c ≠ d) {A : Op n} (ha : Commute (inverseEnergy U) A) :
    heightProjection U c * A * -charge * (heightProjection U d)ᵀ = 0 := by
  rw [ends_transport h,mul_assoc (heightProjection U c) A,← (height_commutes ha d).eq,
    ← mul_assoc,separate_heights hc hd hne,zero_mul,zero_mul]

#print axioms XuGap.SeaRows.spin_star
#print axioms XuGap.SeaRows.charge_star
#print axioms XuGap.SeaRows.charge_square
#print axioms XuGap.SeaRows.charge_inverse
#print axioms XuGap.SeaRows.partner
#print axioms XuGap.SeaRows.skew_matrix
#print axioms XuGap.SeaRows.ends_transport
#print axioms XuGap.SeaRows.equal_ends
#print axioms XuGap.SeaRows.mixed_ends

end XuGap.SeaRows
