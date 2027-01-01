import TargetGenerationWords.Translation

/-! One bounded subneighbourhood and one time shift for a whole finite list. The empty list and the empty support are allowed. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
def above (U : Set Space) := ∀ x ∈ closure U, 0 < x 3

theorem later_region {U : Set Space} (hu : IsCompact (closure U)) :
    ∀ᶠ t : ℝ in atTop, above (region (-t) U) := by
  obtain ⟨C,hC⟩ := hu.isBounded.exists_norm_le
  filter_upwards [eventually_gt_atTop C] with t ht
  unfold above
  rw [region_closure]
  intro x hx
  have a := (PiLp.norm_apply_le (slide (-t) x) 3).trans_lt ((hC _ hx).trans_lt ht)
  rw [Real.norm_eq_abs] at a
  have b := (abs_lt.mp a).1
  change -t < (x - (- -t • e₃)) 3 at b
  rw [PiLp.sub_apply,axis] at b
  linarith

theorem later_word {α : Type} {u : Word α} (b : Disjoined u) :
    ∀ᶠ t : ℝ in atTop, future (back (-t) u) := by
  filter_upwards [below_time b] with t ht
  refine ⟨disjoint_back _ b,fun e he x hx => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have p := ht a ha _ (move_supp hx)
  rw [PiLp.sub_apply,axis] at p
  linarith

theorem together {α : Type} {U : Set Space} (hu : IsCompact (closure U))
    {L : List (Word α)} (b : ∀ w ∈ L, Beside U w) :
    ∃ t : ℝ, above (region t U) ∧
      ∀ w ∈ L.map (back t), future w ∧ Beside (region t U) w := by
  have p : ∀ᶠ t : ℝ in atTop, ∀ w ∈ L, future (back (-t) w) :=
    (eventually_all_finite L.finite_toSet).mpr fun w hw => later_word (b w hw).1
  obtain ⟨t,a,h⟩ := ((later_region hu).and p).exists
  refine ⟨-t,a,fun w hw => ?_⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
  exact ⟨h u hu,beside_back _ (b u hu)⟩

theorem beside_shrink {α : Type} {U D : Set Space} {w : Word α} (b : Beside U w)
    (le : D ⊆ U) : Beside D w :=
  ⟨b.1,fun e he => (b.2 e he).mono_left (closure_mono le)⟩

theorem inside_grow {M : Submodule ℂ V} {U D : Set Space} {w : Word V}
    (b : Inside M D w) (le : D ⊆ U) : Inside M U w :=
  ⟨b.1,b.2.1,fun e he => (b.2.2 e he).trans le⟩

end
end TargetGenerationWords

#print axioms TargetGenerationWords.above
#print axioms TargetGenerationWords.later_region
#print axioms TargetGenerationWords.later_word
#print axioms TargetGenerationWords.together
#print axioms TargetGenerationWords.beside_shrink
#print axioms TargetGenerationWords.inside_grow
