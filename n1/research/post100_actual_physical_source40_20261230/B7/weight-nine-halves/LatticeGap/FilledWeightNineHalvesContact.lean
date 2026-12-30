import LatticeGap.FilledWeightFourMixed
/-! Actual top odd weight-nine-halves contact-free bare stencils. The
cubic-color epsilon uses distinct colors; every pair contact vanishes because
the original charge is color diagonal. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace LatticeGap.FilledWeightNineHalves
open FilledCentered
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem unit_contact_different_color (x : Site n) (α β : Fin 4)
    (c d : Fin 3) (h : c ≠ d) :
    fineContact (FilledWeightThree.unitRow x α c) (FilledWeightThree.unitRow x β d) = 0 := by
  unfold FilledWeightThree.unitRow fineContact XuGap.ActualFilledCenteredNative948.fineContact
  simp [Matrix.one_apply,charge,liftSpin,Finset.sum_ite_eq']
  rw [Finset.sum_eq_single (x,α,c)]
  · simp [h]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

omit [NeZero n] in
theorem triple_contact_free (f g h : NativeRow n)
    (hfg : fineContact f g = 0) (hfh : fineContact f h = 0) (hgh : fineContact g h = 0) :
    ordinaryCentered [f,g,h] = row f * row g * row h := by
  unfold ordinaryCentered XuGap.ActualFilledCenteredNative948.centered
  simp [XuGap.ActualFilledCenteredNative948.centeredAux,Fin.sum_univ_succ,hfg,hfh,hgh,mul_assoc]
  rfl

def cubicRaw (α β γ : Fin 4) (c d e : Fin 3) : Raw :=
  word [(.gluino [] α,c),(.gluino [] β,d),(.gluino [] γ,e)]
def fdRaw (ρ σ μ α : Fin 4) (c : Fin 3) : Raw :=
  word [(.curv [] ρ σ,c),(.gluino [μ] α,c)]
def dfRaw (ρ σ μ α : Fin 4) (c : Fin 3) : Raw :=
  word [(.curv [μ] ρ σ,c),(.gluino [] α,c)]

theorem cubic_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (α β γ : Fin 4) (c d e : Fin 3) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    centeredPolyAt a U x (cubicRaw α β γ c d e) = polyAt a U x (cubicRaw α β γ c d e) := by
  rw [cubicRaw,centeredPolyAt_monomial]
  have h := triple_contact_free (FilledWeightThree.unitRow x α c)
    (FilledWeightThree.unitRow x β d) (FilledWeightThree.unitRow x γ e)
    (unit_contact_different_color x α β c d hcd)
    (unit_contact_different_color x α γ c e hce)
    (unit_contact_different_color x β γ d e hde)
  simp only [FilledWeightThree.unitRow,mul_assoc] at h
  simp [centeredWordAt,wordWeight,gaugeFactor,spinFactor,Letter.weight,word,polyAt,factorAt,
    spinDiffs,smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,h]
  rw [← Real.rpow_add ha,← Real.rpow_add ha]
  norm_num

theorem fd_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ρ σ μ α : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (fdRaw ρ σ μ α c) = polyAt a U x (fdRaw ρ σ μ α c) := by
  rw [fdRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,wordWeight,gaugeFactor,spinFactor,ordinaryCentered_single,
    Letter.weight,word,polyAt,factorAt,spinDiffs,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← Real.rpow_add ha]
  norm_num
  rw [← Algebra.smul_def, ← smul_assoc, Complex.real_smul]

theorem df_no_contact (a : ℝ) (ha : 0 < a) (U : Config n) (x : Site n)
    (ρ σ μ α : Fin 4) (c : Fin 3) :
    centeredPolyAt a U x (dfRaw ρ σ μ α c) = polyAt a U x (dfRaw ρ σ μ α c) := by
  rw [dfRaw,centeredPolyAt_monomial]
  simp [centeredWordAt,wordWeight,gaugeFactor,spinFactor,ordinaryCentered_single,
    Letter.weight,word,polyAt,factorAt,spinDiffs,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [← Real.rpow_add ha]
  norm_num
  rw [← Algebra.smul_def, ← smul_assoc, Complex.real_smul]

#print axioms unit_contact_different_color
#print axioms triple_contact_free
#print axioms cubic_no_contact
#print axioms fd_no_contact
#print axioms df_no_contact
end LatticeGap.FilledWeightNineHalves
end
