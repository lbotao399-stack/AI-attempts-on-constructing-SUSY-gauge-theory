import WeightTurn.Entries
import WeightTurn.Phase

/-! The exact sign on every raw block. Reversal of the profile produces the term twice the derivative order. Equal dimension never gives a defect. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

variable {tr : Trajectory} {R : Renormalization tr} {i N d : ℕ} {V : Label}

theorem wrong_phase (r : Reflects R i N) (h : PureWeight d V)
    (γ : List (Fin 4)) (m : ℕ) :
    entry R i N (lQuarter V) γ m =
    (if exceptional d m γ.length then (-1:ℂ) else 1) •
      rawQuarter (entry R i N V γ m) := by
  apply smul_right_injective Raw (pow_ne_zero d Complex.I_ne_zero)
  dsimp only
  rw [reversed r h,smul_smul]
  by_cases t : entry R i N V γ m = 0
  · simp [t]
  obtain ⟨a,b⟩ := in_band h.mem t
  rw [phase_ratio a b (same_parity t (parity_entry r h γ m))]

theorem wrong_coeff (r : Reflects R i N) (h : PureWeight d V)
    (γ : List (Fin 4)) (l : List Factor) :
    coeffL l (R.ren i N (lQuarter V) γ) =
    (if exceptional d (wordWeight l) γ.length then (-1:ℂ) else 1) *
      coeffL l (rawQuarter (R.ren i N V γ)) := by
  have p := congrArg (coeffL l) (wrong_phase r h γ (wordWeight l))
  simp only [entry,← axial,map_smul,smul_eq_mul,pick,if_pos rfl] at p
  exact p

theorem exact_small (r : Reflects R i N) (h : PureWeight d V)
    (γ : List (Fin 4)) (p : d < 8 + 2*γ.length) :
    R.ren i N (lQuarter V) γ = rawQuarter (R.ren i N V γ) := by
  apply ext_coeff
  intro l
  rw [wrong_coeff r h,if_neg (by unfold exceptional;omega),one_mul]

end WeightTurn

#print axioms WeightTurn.wrong_phase
#print axioms WeightTurn.wrong_coeff
#print axioms WeightTurn.exact_small
