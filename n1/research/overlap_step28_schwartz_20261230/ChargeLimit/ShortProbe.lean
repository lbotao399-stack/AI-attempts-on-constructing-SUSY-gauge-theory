import ChargeLimit.Minimal

/-! Vacuum tests suffice. The bra has length at most one for
conservation, two for the transformation law and three for either
algebra relation. -/
noncomputable section
open Paper ChargeLimit.Physical.Moment
open scoped InnerProductSpace
namespace ChargeLimit.Physical.TestFamily

variable (B : TestFamily) {T : QuantumTheory}

abbrev ShortBatch := {s : Finset B.Equation // s.card ≤ 6 ∧ ∀ q ∈ s, B.Short q}

instance : Countable B.ShortBatch := by
  unfold ShortBatch
  infer_instance

theorem short_determining (W : IsWightman T) : ∃ s : B.ShortBatch, B.DeterminesAtZero (kin W) s.val := by
  classical
  obtain ⟨s,hc,he⟩ := Monomials.six
    (fun q : {q // B.Short q} => B.error_row (kin W) q.val)
  refine ⟨⟨s.image Subtype.val,Finset.card_image_le.trans hc,?_⟩,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact i.property
  · intro z y w t ht
    rw [← B.short_equations W z y w t ht]
    simpa only [Finset.forall_mem_image,Subtype.forall] using he z y w t

theorem short_approximate_iff (W : IsWightman T) (hi : Interacting T) :
    (∀ s : B.ShortBatch, B.Approximate (kin W) s.val) ↔
      ∃ z y w, WardData (kin W) z y w := by
  refine ⟨fun h => ?_,fun h s => (B.approximate_iff W hi).mpr h ⟨s.val,s.property.1⟩⟩
  obtain ⟨s,hs⟩ := B.short_determining W
  obtain ⟨x,hx⟩ := B.attain W hs (h s)
  obtain ⟨hz,ht⟩ := (B.data_zero _ _ _).mp hx
  exact ⟨x 0,x 1,x 2,(B.checks_iff W hi).mpr
    ⟨ht,(B.physical_equations _ _ _ _).mp ((hs _ _ _ 1 ht).mp hz)⟩⟩

end ChargeLimit.Physical.TestFamily
