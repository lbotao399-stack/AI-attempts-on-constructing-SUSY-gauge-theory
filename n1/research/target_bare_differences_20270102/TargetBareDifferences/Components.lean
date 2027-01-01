import TargetBareDifferences.Substitution
import TargetBareDifferences.Pullback

/-! Projection onto the untagged seed and the successive signed paths. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open Classical

def sample (o : Option Point) : End := plug (wires_fill o)

def part : Path → End
  | [] => sample none
  | a :: w => sample (some (address (a :: w))) - sample none

theorem sample_eval (o : Option Point) (v : Bare) (U : Links) :
    (sample o v).val U = v.val (fill o U) := plug_read _ v U

theorem part_eval (a : Axis) (w : Path) (v : Bare) (U : Links) :
    (part (a :: w) v).val U =
      v.val (fill (some (address (a :: w))) U) - v.val (fill none U) := by
  change (sample _ v).val U - (sample none v).val U = _
  rw [sample_eval, sample_eval]

theorem near_edge (e : Edge) :
    {w : Path | incident (hub (address w)) e}.Finite := by
  have h := (Set.finite_singleton (tip e)).insert e.1
  exact h.preimage (hub_inj.comp address_injective).injOn

def Local (v : Links → Gluinos) : Prop :=
  ∃ s : Set Path, s.Finite ∧
    ∀ w, w ∉ s → ∀ U, v (fill (some (address w)) U) = v (fill none U)

theorem edge_local (e : Edge) {w : Path} (h : ¬incident (hub (address w)) e)
    (U : Links) : fill (some (address w)) U e = fill none U e := by
  by_cases k : e ∈ Set.range middle
  · obtain ⟨d,rfl⟩ := k
    rw [fill_in, fill_in]
  · rw [fill_out k, fill_out k]
    simp [light, h]

theorem finite_probe (v : Bare) : Local v.val := by
  refine Algebra.adjoin_induction (p := fun f _ => Local f) ?_ ?_ ?_ ?_ v.property
  · rintro _ (⟨⟨e,a,b⟩,rfl⟩ | ⟨q,rfl⟩)
    · refine ⟨_, near_edge e, fun w hw U => ?_⟩
      dsimp only
      rw [edge_local e hw U]
    · exact ⟨∅, Set.finite_empty, fun _ _ _ => rfl⟩
  · exact fun _ => ⟨∅, Set.finite_empty, fun _ _ _ => rfl⟩
  · rintro x y _ _ ⟨r,f,a⟩ ⟨s,g,b⟩
    refine ⟨_, f.union g, fun w h U => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, a w (fun t => h (.inl t)), b w (fun t => h (.inr t))]
  · rintro x y _ _ ⟨r,f,a⟩ ⟨s,g,b⟩
    refine ⟨_, f.union g, fun w h U => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, a w (fun t => h (.inl t)), b w (fun t => h (.inr t))]

theorem part_finite (v : Bare) : Function.HasFiniteSupport (fun w => part w v) := by
  obtain ⟨r,h,p⟩ := finite_probe v
  apply (h.insert ([] : Path)).subset
  rintro (_|⟨a,w⟩) h
  · exact Set.mem_insert _ _
  · right
    by_contra hh
    apply h
    apply Subtype.ext
    funext U
    rw [part_eval, p _ hh, sub_self]
    rfl

end
end TargetBareDifferences

#print axioms TargetBareDifferences.sample
#print axioms TargetBareDifferences.part
#print axioms TargetBareDifferences.sample_eval
#print axioms TargetBareDifferences.part_eval
#print axioms TargetBareDifferences.near_edge
#print axioms TargetBareDifferences.Local
#print axioms TargetBareDifferences.edge_local
#print axioms TargetBareDifferences.finite_probe
#print axioms TargetBareDifferences.part_finite
