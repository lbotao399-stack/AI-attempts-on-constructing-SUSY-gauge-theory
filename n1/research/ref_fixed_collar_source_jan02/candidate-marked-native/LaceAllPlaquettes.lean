import YM.RG.Masks
set_option autoImplicit false
noncomputable section
namespace YM.RG
open Lattice Finset
variable {n:Side} {G:Gauge}
/-- On the actual no-flags sector, no face can exceed the original
strict flag threshold. Equality is included and not discarded. -/
lemma all_faces_of_no_flags (t:ℝ) (U:Config G n) (h:flags t U=∅) :
    ∀ p:Face (Per n),G.chord (faceValue U p)≤t := by
  intro p
  by_contra! H
  have hm:p.1∈flags t U := (flags_spec _ _ _).2 ⟨p,by simp [touched,square,visits],H⟩
  rw [h] at hm
  exact notMem_empty _ hm
end YM.RG
