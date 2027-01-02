import TargetThinNull.Number

/-! Use the same lower polynomial on the entire spectator list. Nothing is chosen after a bra is specified. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {V : Type} {D E Y : SumOf V} {L : List (Word V)}
  {P : Word V → Prop} {W : Word V → ℂ} {θ : Word V → Word V}

theorem legal_join : legal L (Y ++ D) ↔ legal L Y ∧ legal L D := by
  constructor
  · intro h
    exact ⟨fun w hw t ht => h w hw t (List.mem_append_left _ ht),
      fun w hw t ht => h w hw t (List.mem_append_right _ ht)⟩
  · rintro ⟨p,q⟩ w hw t ht
    exact (List.mem_append.mp ht).elim (p w hw t) (q w hw t)

theorem replace (a : equal W θ L E (Y ++ D)) (y : uses P Y)
    (b : discarded W θ L P D) : discarded W θ L P E := by
  obtain ⟨K,t,h⟩ := b
  refine ⟨Y ++ K,fun x hx => (List.mem_append.mp hx).elim (y x) (t x),a.1,
    legal_join.mpr ⟨(legal_join.mp a.2.1).1,h.2.1⟩,?_⟩
  intro w hw s hs
  rw [a.2.2 w hw s hs]
  have e := h.2.2 w hw s hs
  simp only [TargetThinQuotient.scalar,List.map_append,List.sum_append] at e ⊢
  rw [e]

end
end TargetThinNull

#print axioms TargetThinNull.legal_join
#print axioms TargetThinNull.replace
