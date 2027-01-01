import TargetGenerationSeeds.Lift

/-! Finite lower spans commute with the projection without requiring an injective or surjective projection. Lift a whole interior combination without changing the coefficients. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetBareTransport (words)
open TargetGenerationWords
open scoped SchwartzMap ContDiff
variable {U V : Type} {g : U → V} {D0 : Set Space}
  {B : ℕ → Set U} {f : Test} {u : Word U} {v : Word V}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {P : U →ₗ[ℂ] V} {k : ℕ} {M : Submodule ℂ U}
theorem map_lower (P : U →ₗ[ℂ] V) (B : ℕ → Set U) (k : ℕ) :
    Submodule.map P (lowerSpan B k) = lowerSpan (image P B) k := by
  simp only [lowerSpan,Submodule.map_span,Set.image_iUnion,image]

theorem send_inside (P : U →ₗ[ℂ] V) (h : Inside M D0 u) :
    Inside (M.map P) D0 (words P u) := by
  refine ⟨(TargetBareTransport.disjoined P).mpr h.1,?_,?_⟩
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact ⟨r.1,h.2.1 r hr,rfl⟩
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact h.2.2 r hr

theorem lift_inside (h : Inside (M.map P) D0 v) :
    ∃ w : Word U, words P w = v ∧ Inside M D0 w := by
  obtain ⟨w,rfl,hw⟩ := lift_word (g := P) (C := M) h.2.1
  refine ⟨w,rfl,(TargetBareTransport.disjoined P).mp h.1,hw,?_⟩
  intro e he
  exact h.2.2 (P e.1,e.2) (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem send_inside_sum (P : U →ₗ[ℂ] V) {E : SumOf U}
    (h : ∀ t ∈ E, Inside (lowerSpan B k) D0 t.2 ∧ t.2.length ≤ 4) :
    ∀ t ∈ push P E, Inside (lowerSpan (image P B) k) D0 t.2 ∧ t.2.length ≤ 4 := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  rw [← map_lower]
  exact ⟨send_inside P (h r hr).1, (map_length _ _).le.trans (h r hr).2⟩

theorem lift_inside_sum {E : SumOf V}
    (h : ∀ t ∈ E, Inside (lowerSpan (image P B) k) D0 t.2 ∧ t.2.length ≤ 4) :
    ∃ R : SumOf U, push P R = E ∧
      ∀ t ∈ R, Inside (lowerSpan B k) D0 t.2 ∧ t.2.length ≤ 4 := by
  induction E with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons e E ih =>
    obtain ⟨he,hl⟩ := h e List.mem_cons_self
    rw [← map_lower] at he
    obtain ⟨w,eq,hw⟩ := lift_inside he
    obtain ⟨R,hR,iR⟩ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    refine ⟨(e.1,w)::R, ?_,?_⟩
    · change (e.1,words P w)::push P R = e::E
      rw [eq,hR]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨hw, (map_length P w).symm.le.trans ((congrArg List.length eq).le.trans hl)⟩
      · exact iR t ht

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.map_lower
#print axioms TargetGenerationSeeds.send_inside
#print axioms TargetGenerationSeeds.lift_inside
#print axioms TargetGenerationSeeds.send_inside_sum
#print axioms TargetGenerationSeeds.lift_inside_sum
