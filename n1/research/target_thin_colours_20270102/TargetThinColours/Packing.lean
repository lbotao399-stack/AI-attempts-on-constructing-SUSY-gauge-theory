import TargetThinColours.Concatenate

/-! List form of the singlet. Its product law holds on disjoint roots, without any separation assumption on the physical sites. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
def packed (l : List (Root N)) : Grassmann N := singlet l.get

theorem packed_ofFn (r : Fin j → Root N) : packed (List.ofFn r) = singlet r := by
  apply regroup
  rw [List.ofFn_get]

theorem packed_perm {l q : List (Root N)} (h : l.Perm q) : packed l = packed q := by
  apply regroup
  rwa [List.ofFn_get,List.ofFn_get]

theorem packed_nil (N : ℕ+) : packed ([] : List (Root N)) = 1 := by
  let r : Fin 0 → Root N := Fin.elim0
  have hempty : List.ofFn r = [] := List.ofFn_zero
  rw [← hempty,packed_ofFn,singlet]
  rw [show choices r = univ by
        ext u
        simp only [mem_choices,mem_univ,iff_true]
        exact Function.injective_of_subsingleton _,
      Fintype.sum_unique]
  simp [word]

theorem packed_append {l q : List (Root N)} (h : l.Disjoint q) :
    packed (l ++ q) = packed l * packed q := by
  have d (i : Fin l.length) (k : Fin q.length) : l.get i ≠ q.get k := by
    intro e
    apply h (List.get_mem l i)
    rw [e]
    exact List.get_mem q k
  unfold packed
  rw [← append_singlet d]
  apply regroup
  rw [List.ofFn_get,List.ofFn_add]
  have left : (fun i : Fin l.length => (Fin.append l.get q.get) (Fin.castAdd q.length i)) = l.get :=
    funext (Fin.append_left _ _)
  have right : (fun i : Fin q.length => (Fin.append l.get q.get) (Fin.natAdd l.length i)) = q.get :=
    funext (Fin.append_right _ _)
  change List.Perm _ (List.ofFn (fun i => (Fin.append l.get q.get) (Fin.castAdd q.length i)) ++ _)
  rw [left,right,List.ofFn_get,List.ofFn_get]

theorem copies (r : Root N) (m : ℕ) :
    packed (List.replicate m r) = singlet (fun _ : Fin m => r) := by
  rw [← List.ofFn_const,packed_ofFn]

end
end TargetThinColours

#print axioms TargetThinColours.packed
#print axioms TargetThinColours.packed_ofFn
#print axioms TargetThinColours.packed_perm
#print axioms TargetThinColours.packed_nil
#print axioms TargetThinColours.packed_append
#print axioms TargetThinColours.copies
