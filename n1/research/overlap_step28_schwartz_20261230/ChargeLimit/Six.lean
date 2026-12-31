import ChargeLimit.LineRank

/-! A six-equation bound for the exact zero sets, uniform also at
t = 0. The same six equations need not control the *size* of errors
elsewhere. The compactness argument uses zeros only. -/
noncomputable section
namespace ChargeLimit.Monomials
abbrev Formula := ℂ → ℂ → ℂ → ℂ → ℂ

def Solves (P : Formula) : Prop :=
  ∃ a b c : ℂ, c ≠ 0 ∧ P = fun z y w _ => z*a+y*b-w*c

lemma Shape.independent {P : Formula} (h : Shape P) (ht : ¬ Solves P) (z y w t : ℂ) :
    P z y w t = P z y 0 t := by
  cases h with
  | first a b c =>
    have hc : c = 0 := Classical.byContradiction fun hn => ht ⟨a,b,c,hn,rfl⟩
    simp only [hc,mul_zero]
  | second | mixed => rfl

theorem six {ι : Type*} {P : ι → Formula} (h : ∀ i, Row (P i)) :
    ∃ s : Finset ι, s.card ≤ 6 ∧
      ∀ z y w t, (∀ i ∈ s, P i z y w t = 0) ↔ ∀ i, P i z y w t = 0 := by
  classical
  by_cases hc : ∃ i, Solves (P i)
  · obtain ⟨i,a,b,c,hc,hi⟩ := hc
    obtain ⟨s,hs,he⟩ := plane_five fun j => (h j).shape.restrict (a/c) (b/c)
    refine ⟨insert i s,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs),
      fun z y w t => ⟨fun hz => ?_,fun h' j _ => h' j⟩⟩
    have hw := hz i (Finset.mem_insert_self ..)
    rw [hi] at hw
    have heq : w = z*(a/c)+y*(b/c) := by
      rw [← mul_div_assoc,← mul_div_assoc,← add_div,eq_div_iff hc]
      exact (sub_eq_zero.mp hw).symm
    subst w
    exact he z y t fun j hj => hz j (Finset.mem_insert_of_mem hj)
  push Not at hc
  obtain ⟨s,hs,he⟩ := plane_five fun j => (h j).shape.restrict 0 0
  refine ⟨s,hs.trans (by decide),fun z y w t => ⟨fun hz j => ?_,fun h' j _ => h' j⟩⟩
  simp only [mul_zero,add_zero] at he
  rw [(h j).shape.independent (hc j)]
  exact he z y t (fun k hk => ((h k).shape.independent (hc k) z y w t).symm.trans (hz k hk)) j

end ChargeLimit.Monomials
