import TargetReconstruction.FluxInputs
import TargetReconstruction.Statements.AverageInputs

/-! # The vacuum energy density is never negative -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper Flux
open scoped Topology

/-- If the sum over `α` is not positive, each term is zero: it is real and not negative, by `positiveNode_of` for the theory of the average. -/
theorem upperVacuum : UpperVacuum := by
  intro V _ _ o o' G j d δ δstar z y w hE hL hl h
  refine ⟨h.flux, ?_⟩
  obtain ⟨T, W, R, C, -⟩ := reconstruction V o G hE
  have odd μ α := oddNode V o o' j z y hL μ α
  have con α : Conserved G fun μ => j (current z y μ (Fin.castAdd 2 α)) := conserved_of hl.derivative (hl.conserved _)
  have pos α : (G 1 0 fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α))))).im = 0 ∧ 0 ≤ (G 1 0 fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α))))).re := by
    have com := commuteNode_of (jumpNode_of exchangeNode) smearNode V o G hE T W R C _ (δ α) (fun μ => (odd μ _).1) (con α)
      (bumpNode V o G hE _ _ (con α) fun k u x hx i => h.flux α k u x hx i)
    have e := C 1 (fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α))))) 0 fun i k ik => absurd ik (by omega)
    have n : number T (δ α (o.star (j (current z y 3 (Fin.castAdd 2 α))))) = G 1 0 fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α)))) := by
      rw [← e, number]; congr 1; funext i μ; simp [euclidean]
    exact n ▸ positiveNode_of latticeNode V o T W R _ _ (odd _ _).1 com
  have s := h.vacuum
  rw [Fin.sum_univ_two] at s
  intro α
  refine Complex.ext ?_ (pos α).1
  have h0 := (pos 0).2
  have h1 := (pos 1).2
  fin_cases α
  · exact le_antisymm (by dsimp at *; linarith) h0
  · exact le_antisymm (by dsimp at *; linarith) h1

end TargetReconstruction
