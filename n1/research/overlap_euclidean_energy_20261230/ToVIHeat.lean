import ToVIInput
import ChVRead
import ChVHeat

/-! The spectral heat action gives a lift. All products use only nonnegative gaps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory ChiralValues
namespace OSInsertion
variable {T : Theory} {n : ℕ} {B : T.U.BorelCalculus} {P : ℝ → T.H →L[ℂ] T.H}
  {D : (E4 → ℂ) → Module.End ℂ T.U.smooth}

theorem heat_lift (m : Matches B P) (d : Realizes B D) :
    Lift T P (fun t => D (heat t)) := by
  intro t ht v
  rw [m _ ht]
  exact d _ (heat_bdd ht) _

theorem lift_exists (m : Matches B P) : ∃ Q, Lift T P Q := by
  obtain ⟨D,d⟩ := ChiralValues.realizes B
  exact ⟨_,heat_lift m d⟩

theorem inserted (m : Matches B P) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth)
    (V : Fin (n+1) → T.L) {x : Fin (n+1) → E4} (p : EuclideanTotal.Positive x)
    (h : Fin (n+1) → Test) :
    insertions T P (fun t => D (heat t)) V x h =
      B.read (heat (x (order x 0) 0)) (ordered T D V x h T.Ω : T.H) := by
  unfold insertions
  rw [m _ (p.1 _).le]
  simp only [ordered,orderedTerm,Kernels,List.map_ofFn,Function.comp_def]

#print axioms OSInsertion.heat_lift
#print axioms OSInsertion.lift_exists
#print axioms OSInsertion.inserted
end OSInsertion
