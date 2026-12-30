import ActualHeatPairCoefficient432
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Sum ALL paired occupation coefficients after the one actual positive
band scalar extraction. This is a ket (not a Gibbs mixture). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Step18Aux.Heat
open scoped BigOperators InnerProductSpace
open ActualHeatPairCoefficient432
variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev Pattern (J : Type*) := J→Bool
abbrev PairKet (J : Type*) [Fintype J] := EuclideanSpace ℂ (Pattern J)
def positivePattern (lam : J→ℝ) : Pattern J := fun j=>decide (0<lam j)
def originalHeat (lam : J→ℝ) (u : ℝ) : PairKet J :=
  (WithLp.equiv 2 (Pattern J→ℂ)).symm (fun o => (Real.exp (u*energy lam o):ℂ))
def extractedHeat (lam : J→ℝ) (u : ℝ) : PairKet J :=
  (WithLp.equiv 2 (Pattern J→ℂ)).symm (fun o => (Real.exp (-u*mismatch lam o):ℂ))
def occupiedKet (lam : J→ℝ) : PairKet J :=
  (EuclideanSpace.basisFun (Pattern J) ℂ) (positivePattern lam)

@[simp] theorem extractedHeat_apply (lam : J→ℝ) (u : ℝ) (o : Pattern J) :
    extractedHeat lam u o=(Real.exp (-u*mismatch lam o):ℂ) := rfl
@[simp] theorem occupiedKet_apply (lam : J→ℝ) (o : Pattern J) :
    occupiedKet lam o=(if o=positivePattern lam then 1 else 0) := by
  classical
  simp [occupiedKet,EuclideanSpace.basisFun_apply]
theorem positive_mismatch_zero (lam : J→ℝ) : mismatch lam (positivePattern lam)=0 := by
  unfold mismatch
  simp [positivePattern]
theorem occupiedKet_norm (lam : J→ℝ) : ‖occupiedKet lam‖=1 :=
  (EuclideanSpace.basisFun _ _).orthonormal.norm_eq_one _

theorem original_heat_extract (lam : J→ℝ) (u : ℝ) :
    originalHeat lam u=(Real.exp (u*plusEnergy lam):ℂ)•extractedHeat lam u := by
  ext o
  change (Real.exp (u*energy lam o):ℂ)=_
  rw [heatCoefficient,Complex.ofReal_mul]
  rfl

/-- Every changed occupation pattern is suppressed, not just a selected
single mode. The occupied coefficient itself is exactly one. -/
theorem extracted_error_coordinate (lam : J→ℝ) {u γ : ℝ} (hu : 0≤u)
    (hg : ∀ j,γ≤|lam j|) (o : Pattern J) :
    ‖(extractedHeat lam u-occupiedKet lam) o‖ ≤
      if o=positivePattern lam then 0 else Real.exp (-2*u*γ) := by
  classical
  by_cases ho:o=positivePattern lam
  · subst o
    simp [positive_mismatch_zero]
  · have he : ∃ j, o j≠positivePattern lam j := by
      by_contra! h; exact ho (funext h)
    obtain ⟨j,hj⟩ := he
    rw [if_neg ho]
    change ‖extractedHeat lam u o-occupiedKet lam o‖≤_
    rw [extractedHeat_apply,occupiedKet_apply,if_neg ho,sub_zero,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact anyMismatchSuppressed hu (hg j) hj

theorem sum_coordinate_error (lam : J→ℝ) {u γ : ℝ} (hu : 0≤u)
    (hg : ∀ j,γ≤|lam j|) :
    ∑ o, ‖(extractedHeat lam u-occupiedKet lam) o‖ ≤
      ((2^Fintype.card J:ℕ)-1:ℕ)*Real.exp (-2*u*γ) := by
  classical
  calc
    _ ≤ ∑ o : Pattern J,if o=positivePattern lam then 0 else Real.exp (-2*u*γ) :=
      Finset.sum_le_sum fun o _=>extracted_error_coordinate lam hu hg o
    _ = _ := by
      have h := Finset.sum_erase_add (s:=(Finset.univ : Finset (Pattern J)))
        (fun o=>if o=positivePattern lam then (0:ℝ) else Real.exp (-2*u*γ))
        (Finset.mem_univ (positivePattern lam))
      simp only [if_true,add_zero] at h
      rw [←h]
      calc
        _ = ∑ _o ∈ Finset.univ.erase (positivePattern lam), Real.exp (-2*u*γ) := by
          apply Finset.sum_congr rfl
          intro o ho
          rw [if_neg (Finset.ne_of_mem_erase ho)]
        _ = _ := by
          rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
            Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul]

theorem ket_norm_le_coordinate_sum (x : PairKet J) : ‖x‖≤∑ o,‖x o‖ := by
  classical
  let b := EuclideanSpace.basisFun (Pattern J) ℂ
  have hb := b.sum_repr x
  calc
    ‖x‖ = ‖∑ o, b.repr x o • b o‖ := congrArg norm hb.symm
    _ ≤ ∑ o,‖b.repr x o • b o‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o _
      rw [norm_smul,b.orthonormal.norm_eq_one,mul_one]
      rfl

theorem paired_ket_norm_error (lam : J→ℝ) {u γ : ℝ} (hu : 0≤u)
    (hg : ∀ j,γ≤|lam j|) :
    ‖extractedHeat lam u-occupiedKet lam‖≤
      ((2^Fintype.card J:ℕ)-1:ℕ)*Real.exp (-2*u*γ) :=
  (ket_norm_le_coordinate_sum _).trans (sum_coordinate_error lam hu hg)

/-- A linear endword read on this same whole finite paired ket, with its
actual norm. Does not presume positivity of a mass-inserted ket/bra. -/
theorem paired_endword_error (lam : J→ℝ) {u γ : ℝ} (hu : 0≤u)
    (hg : ∀ j,γ≤|lam j|) (L : PairKet J→L[ℂ]ℂ) :
    ‖L (extractedHeat lam u) - L (occupiedKet lam)‖≤
      ‖L‖ * (((2^Fintype.card J:ℕ)-1:ℕ)*Real.exp (-2*u*γ)) := by
  rw [←map_sub]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (paired_ket_norm_error lam hu hg) (norm_nonneg _))

#print axioms original_heat_extract
#print axioms occupiedKet_norm
#print axioms extracted_error_coordinate
#print axioms sum_coordinate_error
#print axioms paired_ket_norm_error
#print axioms paired_endword_error
end Step18Aux.Heat
