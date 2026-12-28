import XuGap.OccupationBasis

/-!
# One nonzero linear functional fixes the overall phase

The source-to-field factor makes the sign in source order plus
the chirality per complete pair. The calibrated sum is exactly one.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n k : ℕ} [NeZero n]

def sourceAmplitude (D : Op n) (B : Matrix (Fin k) (Slot n) ℂ) :=
  Complex.I^k * pairedIntegral D 0 B

def sourceSign (l : List (PairLabel n)) := (l.map fun x => (x.sign:ℂ)).prod

theorem singleRows_size {I : Type*} (l : List (I → ℂ)) :
    (singleRows l).size = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [singleRows,TestWord.push,ih,List.length_cons]

omit [NeZero n] in
theorem sourceAmplitude_word (D : Op n) (l : List (Slot n → ℂ)) :
    sourceAmplitude D (singleRows l).rows = occupiedCoefficient D l := by
  rw [sourceAmplitude,occupiedCoefficient,amplitude_value]
  exact congrArg (fun k => Complex.I^k * pairedIntegral D 0 (singleRows l).rows)
    (singleRows_size l)

theorem pairCoeff_source (l : List (PairLabel n)) :
    pairCoeff l = sourceSign l * Complex.I^(pairRows l).size := by
  induction l with
  | nil => simp [pairCoeff,sourceSign,pairRows,blankWord]
  | cons x l ih =>
    have h : sourceSign (x::l) = (x.sign:ℂ) * sourceSign l := rfl
    simp only [pairCoeff,pairRows,TestWord.attach,h,pow_add,Complex.I_sq,ih]
    ring

theorem sourceAmplitude_pair (D : Op n) (l : List (PairLabel n)) :
    sourceSign l * sourceAmplitude D (pairRows l).rows = occupation D 0 l := by
  rw [sourceAmplitude,occupation,pairCoeff_source,mul_assoc]

theorem actualU1_source_phase {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}
    (hu : originalActive r U) :
    ((physicalAssignments r.geometry.n).map fun l =>
      sourceSign l * sourceAmplitude (r.actualD U) (pairRows l).rows).sum = 1 := by
  simp_rw [sourceAmplitude_pair]
  exact (actualU1_occupation hu).2

end XuGap

#print axioms XuGap.singleRows_size
#print axioms XuGap.sourceAmplitude_word
#print axioms XuGap.pairCoeff_source
#print axioms XuGap.sourceAmplitude_pair
#print axioms XuGap.actualU1_source_phase
