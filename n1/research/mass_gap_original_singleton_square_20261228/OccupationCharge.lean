import XuGap.ChiralPhase

/-!
# Each nonzero occupation carries half the same index
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem occupation_charge (hu : originalActive r U) {l : List (PairLabel r.geometry.n)}
    (h : occupation (r.actualD U) 0 l ≠ 0) :
    2 * labelCharge l = originalIndex r U := by
  have hg : (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu
  have hh := mul_ne_zero hg h
  rw [← occupation_weighted] at hh
  obtain ⟨z,hz,he⟩ := pairRows_chirality l
  have hf := originalCorrected_selection (r := r) (U := U) hz (right_ne_zero_of_mul hh)
  rw [he] at hf
  exact_mod_cast hf

theorem opposite_phases (hu : originalActive r U) (d : Division (PairLabel r.geometry.n)) :
    (Complex.I ^ labelCharge d.1 * occupation (r.actualD U) 0 d.1) *
    (Complex.I ^ (-labelCharge d.2) * occupation (r.actualD U) 0 d.2) =
    occupation (r.actualD U) 0 d.1 * occupation (r.actualD U) 0 d.2 := by
  by_cases hl : occupation (r.actualD U) 0 d.1 = 0
  · simp [hl]
  by_cases hr : occupation (r.actualD U) 0 d.2 = 0
  · simp [hr]
  have hc : labelCharge d.1 = labelCharge d.2 := by
    have := occupation_charge hu hl
    have := occupation_charge hu hr
    omega
  rw [mul_mul_mul_comm,hc,← zpow_add₀ Complex.I_ne_zero,add_neg_cancel,zpow_zero,one_mul]

end XuGap

#print axioms XuGap.occupation_charge
#print axioms XuGap.opposite_phases
