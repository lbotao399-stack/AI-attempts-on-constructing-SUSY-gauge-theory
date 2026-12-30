import OriginalFilteredLiftReceiver
namespace OriginalQuarter
open scoped DirectSum BigOperators
noncomputable section
variable {ι G : Type*} [Monoid G] (M : ι→Type*)
  [∀i,AddCommGroup (M i)] [∀i,Module ℂ (M i)]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If each chosen quotient section block intertwines the same physical
read, and null blocks are killed by that read, then the entire algebraic
label lift intertwines. The action on null blocks is invisible physically. -/
theorem blockRot_intertwines_read [DecidableEq ι]
    (ρ : ∀i,G→*Module.End ℂ (M i)) (σ : G→*Module.End ℂ V)
    (π : (⨁i,M i)→ₗ[ℂ] V)
    (hb : ∀i g (x : M i),π (DirectSum.lof ℂ ι M i (ρ i g x))=
      σ g (π (DirectSum.lof ℂ ι M i x))) :
    ∀g x,π (blockRot M ρ g x)=σ g (π x) := by
  classical
  intro g x
  have hx : (∑i∈x.support,DirectSum.lof ℂ ι M i (x i))=x := by
    simp only [DirectSum.lof_eq_of]
    exact DirectSum.sum_support_of x
  nth_rw 1 [←hx]
  simp only [map_sum,blockRot_inclusion,hb]
  rw [←map_sum,←map_sum,hx]

/-- Exact physical label read intertwining for the chosen algebraic lift.
The read may be the actual centered physical quotient, without requiring
a reconstructed Hilbert space or arbitrary label action equality. -/
theorem chosenLift_intertwines_read [DecidableEq ι]
    {L : Type*} [AddCommGroup L] [Module ℂ L]
    (e : L≃ₗ[ℂ] (⨁i,M i)) (ρ : ∀i,G→*Module.End ℂ (M i))
    (σ : G→*Module.End ℂ V) (π : L→ₗ[ℂ] V)
    (hb : ∀i g (x : M i),π (e.symm (DirectSum.lof ℂ ι M i (ρ i g x)))=
      σ g (π (e.symm (DirectSum.lof ℂ ι M i x)))) :
    ∀g x,π (chosenLift M e ρ g x)=σ g (π x) := by
  intro g x
  have h := blockRot_intertwines_read M ρ σ (π.comp e.symm.toLinearMap) hb g (e x)
  change π (e.symm (blockRot M ρ g (e x)))=σ g (π (e.symm (e x))) at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

#print axioms blockRot_intertwines_read
#print axioms chosenLift_intertwines_read
end
end OriginalQuarter
