import XuGap.CompleteSelection
import XuGap.RepeatedProbes

/-!
# Summing the squared amplitudes over all occupations
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I X : Type*}

def rowAlphabet (p : X → ReplicaProbe I) (l : List X) :=
  l.flatMap fun x => [(p x).1,(p x).2]

theorem full_to_sublists (p : X → ReplicaProbe I) (l : List X) (F : List (I → ℂ) → ℂ) :
    ((rowAlphabet p l).sublists'.map F).sum = ((fullChoices p l).map F).sum := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [fullChoices_step,← ih]
    have h : rowAlphabet p (x::l) = (p x).1 :: (p x).2 :: rowAlphabet p l := rfl
    rw [h,List.sublists'_cons,List.sublists'_cons]
    unfold admitBoth
    simp only [List.map_append,List.map_map,List.sum_append,Function.comp_def,List.sum_map_add]
    ring

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem original_full_norm (hu : originalActive r U) (l : List (PairLabel r.geometry.n)) :
    ((rowAlphabet rowChoice l).sublists'.map (amplitudeSquare (r.actualD U))).sum =
    (l.sublists'.map (occupation (r.actualD U) 0)).sum ^ 2 := by
  rw [full_to_sublists]
  exact fullChoices_square rowChoice l _ _ (amplitude_repeat (original_pairShape hu))
    (occupation_repeat _) (actualU1_square hu)

theorem actualU1_complete_norm (hu : originalActive r U) :
    ((rowAlphabet rowChoice (originalPairFrame r.geometry.n)).sublists'.map
      (amplitudeSquare (r.actualD U))).sum = 1 := by
  have h := (actualU1_occupation hu).2
  unfold physicalAssignments at h
  rw [original_full_norm hu,h,one_pow]

end XuGap

#print axioms XuGap.full_to_sublists
#print axioms XuGap.original_full_norm
#print axioms XuGap.actualU1_complete_norm
