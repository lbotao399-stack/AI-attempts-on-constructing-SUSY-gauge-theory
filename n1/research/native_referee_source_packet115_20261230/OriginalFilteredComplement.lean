import OriginalFilteredCoordinates
namespace OriginalQuarter
open scoped DirectSum
noncomputable section
variable {L : Type*} [AddCommGroup L] [Module ℂ L]
/-- Algebraic successive complements always exist over ℂ, before
choosing the physical and null angular actions. This construction by
itself makes no claim of their equivariance. -/
theorem monotone_filtration_has_increments (A : ℕ→Submodule ℂ L)
    (hm : Monotone A) :
    ∃B : ℕ→Submodule ℂ L,
      B 0=A 0 ∧ (∀n,A (n+1)=A n⊔B (n+1)) ∧
        (∀n,Disjoint (A n) (B (n+1))) := by
  classical
  choose C hC using fun n=>Submodule.exists_isCompl (A n)
  let B : ℕ→Submodule ℂ L := fun n=>match n with
    | 0 => A 0
    | n+1 => C n⊓A (n+1)
  refine ⟨B,rfl,?_,?_⟩
  · intro n
    change A (n+1)=A n⊔C n⊓A (n+1)
    rw [←sup_inf_assoc_of_le _ (hm (Nat.le_succ n)),(hC n).sup_eq_top,top_inf_eq]
  · intro n
    change Disjoint (A n) (C n⊓A (n+1))
    exact (hC n).disjoint.mono_right inf_le_left

/-- Any exhaustive monotone algebraic filtration admits canonical support
coordinates; the chosen actual representation must use the further
physical/null parity-adapted complements, not an arbitrary one. -/
theorem monotone_filtration_coordinates (A : ℕ→Submodule ℂ L)
    (hm : Monotone A) (ht : (⨆n,A n)=⊤) :
    ∃(B : ℕ→Submodule ℂ L) (e : L≃ₗ[ℂ] (⨁i,B i)),
      ∀n x,x∈A n ↔ ∀i,n<i→e x i=0 := by
  obtain ⟨B,h0,hs,hd⟩ := monotone_filtration_has_increments A hm
  obtain ⟨e,he⟩ := nested_increments_coordinates A B h0 hs hd ht
  exact ⟨B,e,he⟩
#print axioms monotone_filtration_has_increments
#print axioms monotone_filtration_coordinates
end
end OriginalQuarter
