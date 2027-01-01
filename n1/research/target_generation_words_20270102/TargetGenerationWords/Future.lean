import TargetGenerationWords.Gram
import TargetReconstruction.Periodic.WordNSchwarz

/-! Future reflection with the reflected word on the left. The parity correction is derived by a cyclic passage through the full product. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
def thetaPlus (o : Ops V) (w : Word V) : Word V := signs o (rf o w)

theorem future_entry (h : PeriodicLaws o d S) (l : Limits S W)
    {u v : Word V} (a : future u) (b : future v) :
    W (thetaPlus o u ++ v) = W (v ++ rf o u) := by
  have c : Disjoined (signs o (rf o u) ++ v) := by
    apply by_tests (join b (to_past o a))
    simp only [List.map_append,signs_tests]
    exact List.perm_append_comm
  simpa only [thetaPlus,signs_twice] using cycle h l _ c

variable {α : Type}

def form (W : Word α → ℂ) (θ : Word α → Word α) {n : ℕ}
    (w : Fin n → Word α) (c : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * c j * W (θ (w i) ++ w j)

def OS (W : Word α → ℂ) (θ : Word α → Word α) : Prop :=
  θ [] = [] ∧ W [] = 1 ∧ ∀ (n : ℕ) (w : Fin n → Word α), (∀ i, future (w i)) →
    ∀ c, realPositive (form W θ w c)

theorem oriented (h : PeriodicLaws o d S) (l : Limits S W) : OS W (thetaPlus o) := by
  refine ⟨rfl,(laws h l).empty,fun n w b c => ?_⟩
  simpa only [form,future_entry h l (b _) (b _)] using on_future h l b c

end
end TargetGenerationWords

#print axioms TargetGenerationWords.thetaPlus
#print axioms TargetGenerationWords.future_entry
#print axioms TargetGenerationWords.form
#print axioms TargetGenerationWords.OS
#print axioms TargetGenerationWords.oriented
