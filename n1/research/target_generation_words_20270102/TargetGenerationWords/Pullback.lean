import TargetGenerationWords.Local

/-! Undo the common shift on just the approximating words. Every coefficient is unchanged. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
variable {U : Set Space} {M : Submodule ℂ V} {t : ℝ}

def returnWords {α : Type} (t : ℝ) (E : SumOf α) : SumOf α :=
  E.map fun z => (z.1,back (-t) z.2)

theorem return_inside {E : SumOf V} (a : ∀ z ∈ E, Inside M (region t U) z.2) :
    ∀ z ∈ returnWords t E, Inside M U z.2 := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  simpa only [region_inverse] using inside_back (-t) (a e he)

theorem return_sum (s : Words.SmearedLaws W) {E : SumOf V}
    (a : ∀ z ∈ E, Inside M (region t U) z.2) {w : Word V} (b : Beside U w) :
    ((returnWords t E).map fun z => z.1 * W (z.2 ++ w)).sum =
      (E.map fun z => z.1 * W (z.2 ++ back t w)).sum := by
  unfold returnWords
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun z hz => congrArg (z.1 * ·) ?_
  have p := translate s (-t) (at_front (beside_back t b) (a z hz))
  rw [back_append,back_back,neg_add_cancel,back_zero] at p
  exact p

theorem place (s : Words.SmearedLaws W) {v : V}
    (k : ∀ {f : Test} {D : Set Space}, HasCompactSupport f → IsOpen D →
      IsCompact (closure D) → above D → tsupport f ⊆ D →
      ∀ {L : List (Word V)}, (∀ w ∈ L, future w ∧ Beside D w) → ∀ {ε : ℝ}, 0 < ε →
        ∃ E : SumOf V, (∀ t ∈ E, Inside M D t.2) ∧
          ∀ w ∈ L, ‖W ((v,f) :: w) - (E.map fun t => t.1 * W (t.2 ++ w)).sum‖ ≤ ε) :
    rightApprox W M v := by
  intro f U cf op sub L b ε ep
  obtain ⟨D,od,fd,du,cd⟩ := exists_open_between_and_isCompact_closure cf.isCompact op sub
  have inc : D ⊆ U := subset_closure.trans du
  have d : ∀ w ∈ L, Beside D w := fun w hw => beside_shrink (b w hw) inc
  obtain ⟨t,A,B⟩ := together cd d
  have oo : IsOpen (region t D) := od.preimage (slide t).continuous
  have cc : IsCompact (closure (region t D)) := by
    rw [region_closure]
    exact (slide t).isCompact_preimage.mpr cd
  have ss : tsupport (Energy.move t f) ⊆ region t D := fun _ hx => fd (slide_mem hx)
  obtain ⟨E,i,r⟩ := k (compact_move cf t) oo cc A ss B ep
  refine ⟨returnWords t E,fun z hz => inside_grow (return_inside i z hz) inc,fun w hw => ?_⟩
  have m := r _ (List.mem_map_of_mem hw)
  have f0 := single (M := ⊤) (v := v) cf fd Submodule.mem_top
  have y : W (back t ((v,f) :: w)) = W ((v,f) :: w) := translate s _ (at_front (d w hw) f0)
  rw [back_cons] at y
  rw [return_sum s i (d w hw),← y]
  exact m

theorem to_right {θ : Word V → Word V} (s : Words.SmearedLaws W) (H : OS W θ)
    {v : V} (k : ket W θ M v) : rightApprox W M v :=
  place s (@fun _ _ cf op cp ab sub _ b _ ep => localize H k cf op cp ab sub b ep)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.returnWords
#print axioms TargetGenerationWords.return_inside
#print axioms TargetGenerationWords.return_sum
#print axioms TargetGenerationWords.place
#print axioms TargetGenerationWords.to_right
