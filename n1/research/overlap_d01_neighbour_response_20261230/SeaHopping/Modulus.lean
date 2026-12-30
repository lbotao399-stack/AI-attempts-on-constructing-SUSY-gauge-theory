import SeaHopping.Jump

/-! Factor the positive Wilson modulus in its actual eigenbasis. No inverse at zero mass is used. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

open ActualU1AdmittedPolarityU01

def absoluteH (U : Config n) : Op n := wilsonH U * polarity (wilsonH U)

def rotorH (U : Config n) : Op n := chir * polarity (wilsonH U)

def rootH (U : Config n) : Op n :=
  let hh := actual_wilson_hermitian U
  spec hh.eigenvectorUnitary.val (fun j => Real.sqrt |hh.eigenvalues j|)

omit [NeZero n] in
theorem real_spec_star (V : Op n) (d : Slot n → ℝ) : star (spec V d) = spec V d := by
  simp only [spec,star_mul,star_star]
  rw [show star (Matrix.diagonal (fun j => (d j:ℂ))) =
      Matrix.diagonal (fun j => (d j:ℂ)) by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.star_apply]
    · simp [Matrix.star_apply,Matrix.diagonal_apply,h,Ne.symm h]]
  rw [mul_assoc]

theorem gram_root (adm : gaugeDensity β U ≠ 0) :
    star (rootH U) * rootH U = absoluteH U := by
  let hh := actual_wilson_hermitian U
  let V := hh.eigenvectorUnitary.val
  have hl : star V * V = 1 := hh.eigenvectorUnitary.property.1
  have e : wilsonH U = spec V hh.eigenvalues := hh.spectral_theorem
  have hs : polarity (wilsonH U) = spec V (pole ∘ hh.eigenvalues) :=
    actual_polarity_is_spectral_sign β U adm
  change star (spec V _) * spec V _ = wilsonH U * polarity (wilsonH U)
  rw [hs]
  conv_rhs => lhs; rw [e]
  rw [real_spec_star,spec_mul _ hl,spec_mul _ hl]
  apply congrArg (spec V)
  funext j
  simp only [Pi.mul_apply,Real.mul_self_sqrt (abs_nonneg _),Function.comp_apply,pole]
  split
  · rename_i hx; simp [abs_of_pos hx]
  · rename_i hx; simp [abs_of_nonpos (le_of_not_gt hx)]

theorem jump_eq (adm : gaugeDensity β U ≠ 0) :
    jump U = rotorH U - star (rotorH U) := by
  rw [jump,skew,rotorH,star_mul,actual_chir_star,actual_polarity_star β U adm]

theorem defect_eq (adm : gaugeDensity β U ≠ 0) :
    defect U = rotorH U * absoluteH U - absoluteH U * star (rotorH U) := by
  have e := actual_polarity_square β U adm
  unfold defect rotorH absoluteH
  rw [star_mul,actual_polarity_star β U adm,actual_chir_star,mul_assoc chir,
    ← mul_assoc (polarity _),← (sign_commutes _).eq,mul_assoc (wilsonH U),e,mul_one,
    mul_assoc (wilsonH U),← mul_assoc (polarity _),e,one_mul]

#print axioms XuGap.SeaHopping.absoluteH
#print axioms XuGap.SeaHopping.rotorH
#print axioms XuGap.SeaHopping.rootH
#print axioms XuGap.SeaHopping.real_spec_star
#print axioms XuGap.SeaHopping.gram_root
#print axioms XuGap.SeaHopping.jump_eq
#print axioms XuGap.SeaHopping.defect_eq

end XuGap.SeaHopping
