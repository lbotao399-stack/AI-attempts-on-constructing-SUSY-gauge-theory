import XuGap.FullNorm
import XuGap.OriginalAlphabet

/-!
# Unit coefficient norm with respect to every physical coordinate

Every canonical coordinate appears once in the alphabet. The
occupied coefficient uses the conventional complex phase.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

theorem rowAlphabet_physical (n : ℕ) [NeZero n] :
    rowAlphabet rowChoice (originalPairFrame n) = (physicalAlphabet n).map basisRow := by
  rw [rowAlphabet,originalPairFrame,physicalAlphabet,List.flatMap_map,List.map_flatMap]
  congr 1
  funext x
  simp only [Function.comp_apply,rowChoice,physicalLabel_mate,physicalPairSlots,
    List.map_cons,List.map_nil]
  rfl

def occupiedCoefficient (D : Op n) (b : List (Slot n → ℂ)) :=
  Complex.I^b.length * amplitude D b

omit [NeZero n] in
theorem occupiedCoefficient_square (D : Op n) (b : List (Slot n → ℂ)) :
    (Complex.normSq (occupiedCoefficient D b) : ℂ) = amplitudeSquare D b := by
  rw [occupiedCoefficient,map_mul,map_pow,Complex.normSq_I,one_pow,one_mul]
  rfl

def occupationKet (D : Op n) (l : List (Slot n)) :=
  occupiedCoefficient D (l.map basisRow)

theorem real_list_sum (l : List ℝ) : (l.sum : ℂ) = (l.map Complex.ofReal).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem actualU1_coefficient_norm {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}
    (hu : originalActive r U) :
    ((physicalAlphabet r.geometry.n).sublists'.map
      fun l => Complex.normSq (occupationKet (r.actualD U) l)).sum = 1 := by
  have h := actualU1_complete_norm hu
  rw [rowAlphabet_physical,physicalAlphabet_map,List.map_map] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one,real_list_sum]
  simp only [occupationKet,List.map_map,Function.comp_def,occupiedCoefficient_square]
  exact h

end XuGap

#print axioms XuGap.rowAlphabet_physical
#print axioms XuGap.occupiedCoefficient_square
#print axioms XuGap.real_list_sum
#print axioms XuGap.actualU1_coefficient_norm
