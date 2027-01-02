import SeedReserves.Positive

/-! Count actual typed labels via their images. A witness may serve several flags, while distinct fine and noise labels never collapse to the same incident site. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

variable {P N Y F B C I : Type} [DecidableEq Y]

theorem union {s : Finset I} {site : I → Finset Y} {j : ℕ}
    (h : ∀ i ∈ s, (site i).card ≤ j) : (s.biUnion site).card ≤ j*s.card := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,smul_eq_mul,mul_comm]

theorem cover (i : I → P ⊕ N ⊕ Y) (S : Finset I) (inj : Set.InjOn i S)
    (f : F → P) (b : B → N) (c : C → Finset Y)
    (Af : Finset F) (Ab : Finset B) (Ac : Finset C)
    (h : ∀ x ∈ S, (∃ p ∈ Af, i x = .inl (f p)) ∨
      (∃ q ∈ Ab, i x = .inr (.inl (b q))) ∨
        ∃ q ∈ Ac, ∃ y ∈ c q, i x = .inr (.inr y))
    (hc : ∀ q, (c q).card ≤ 4) :
    S.card ≤ Af.card + Ab.card + 4*Ac.card := by
  classical
  have members : ∀ x ∈ S, i x ∈
      (Af.image f).disjSum ((Ab.image b).disjSum (Ac.biUnion c)) := by
    intro x hx
    rcases h x hx with ⟨p,hp,e⟩|⟨q,hq,e⟩|⟨q,hq,y,hy,e⟩
    · rw [e,Finset.inl_mem_disjSum]
      exact Finset.mem_image_of_mem _ hp
    · rw [e,Finset.inr_mem_disjSum,Finset.inl_mem_disjSum]
      exact Finset.mem_image_of_mem _ hq
    rw [e,Finset.inr_mem_disjSum,Finset.inr_mem_disjSum]
    exact Finset.mem_biUnion.mpr ⟨q,hq,hy⟩
  refine (Finset.card_le_card_of_injOn i members inj).trans ?_
  rw [Finset.card_disjSum,Finset.card_disjSum,add_assoc]
  exact Nat.add_le_add Finset.card_image_le (Nat.add_le_add Finset.card_image_le
    (union fun q _ => hc q))

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.union
#print axioms XuGap.SeedReserves.cover
