import ConnectedGas.Orders

/-! Restrict an arbitrary finite selection of words to exactly the occurrence labels needed by that selection. Equal labels keep separate multiplicities. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)

def restore (K : Finset I) (t : orders K) : orders I := ⟨t.1,Subtype.val ∘ t.2⟩

theorem restore_injective (K : Finset I) : Function.Injective (restore K) := by
  rintro ⟨n,w⟩ ⟨m,u⟩ e
  change Sigma.mk n (Subtype.val ∘ w) = (⟨m,Subtype.val ∘ u⟩ : orders I) at e
  obtain ⟨rfl,h⟩ := Sigma.mk.inj e
  have same : w = u := funext fun i => Subtype.ext (congrFun (eq_of_heq h) i)
  rw [same]

theorem restrict_words (v : Finset (orders I)) :
    ∃ (K : Finset I) (m : Finset (orders K)), ∀ (f : orders I → ℝ),
      ∑ t ∈ v, f t = ∑ t ∈ m, f (restore K t) := by
  classical
  let K := v.biUnion fun t => Finset.univ.image t.2
  have range (t) (ht : t ∈ v) : t ∈ Set.range (restore K) := by
    have mem (i) : t.2 i ∈ K :=
      Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
    exact ⟨⟨t.1,fun i => ⟨t.2 i,mem i⟩⟩,rfl⟩
  let m := v.preimage (restore K) (restore_injective K).injOn
  have same : m.image (restore K) = v := by
    unfold m
    rw [Finset.image_preimage]
    exact Finset.filter_true_of_mem range
  refine ⟨K,m,fun f => ?_⟩
  rw [← same,Finset.sum_image (restore_injective K).injOn]

omit [DecidableEq T] in
theorem restricted_value (K : Finset I) (d : ℕ) (t : orders K) :
    value A s p d (restore K t) = value (A ∘ Subtype.val) s (p ∘ Subtype.val) d t := rfl

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.restore
#print axioms XuGap.ConnectedGas.restore_injective
#print axioms XuGap.ConnectedGas.restrict_words
#print axioms XuGap.ConnectedGas.restricted_value
