import TargetReconstruction.Periodic.WordNLabels
import TargetReconstruction.Cone.WordsBase
import TargetLabelMotion.Separation

/-! Parity and support transport for disjoint smeared words. All identities concern the original limits, without a point field or a momentum estimate. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
abbrev Limits (S : ℕ → Word V → ℂ) (W : Word V → ℂ) :=
  ∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w))

theorem by_tests {α : Type} {u w : Word α} (h : Disjoined u)
    (p : (u.map Prod.snd).Perm (w.map Prod.snd)) : Disjoined w := by
  have a : ∀ f ∈ u.map Prod.snd, HasCompactSupport f := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    exact h.1 _ he
  have b : (u.map Prod.snd).Pairwise (fun (f g : Test) => Disjoint (tsupport f) (tsupport g)) :=
    List.pairwise_map.mpr h.2
  exact ⟨fun e he => a e.2 (p.mem_iff.mpr (List.mem_map_of_mem he)),
    (List.pairwise_map (f := Prod.snd) (R := fun (f g : Test) =>
      Disjoint (tsupport f) (tsupport g))).mp (p.pairwise b fun z => z.symm)⟩

def signs (o : Ops V) (w : Word V) := w.map fun e => (o.par e.1,e.2)

theorem signs_tests (o : Ops V) (w : Word V) :
    (signs o w).map Prod.snd = w.map Prod.snd := by simp [signs,Function.comp_def]

theorem signs_twice (o : Ops V) (w : Word V) : signs o (signs o w) = w := by
  simp [signs,Function.comp_def,par_par]

theorem same_limit (h : PeriodicLaws o d S) (l : Limits S W) {u w : Word V}
    (a : Disjoined u) (b : Disjoined w)
    (e : ∀ i, Separate (d i) u → S i u = S i w) : W u = W w :=
  tendsto_nhds_unique_of_eventuallyEq (l u a) (l w b)
    ((TargetLabelMotion.eventual_separation h.periods a).mono e)

theorem central (h : PeriodicLaws o d S) (l : Limits S W) {w : Word V}
    (a : Disjoined w) : W w = W (signs o w) := by
  apply same_limit h l a (by_tests a (by rw [signs_tests]))
  have t : ∀ u : Word V, Turned o (-1) (-1) u (signs o u) := by
    intro u
    induction u with
    | nil => exact .nil
    | cons e u ih =>
      refine .cons ⟨rfl,fun x y he => ?_⟩ ih
      rw [quat_inj (he.trans (Cone.Words.centre x).symm)]
  exact fun i hi => (h.rotation i _ _ Cone.Words.right _ _ hi (t w)).symm

end
end TargetGenerationWords

#print axioms TargetGenerationWords.Limits
#print axioms TargetGenerationWords.by_tests
#print axioms TargetGenerationWords.signs
#print axioms TargetGenerationWords.signs_tests
#print axioms TargetGenerationWords.signs_twice
#print axioms TargetGenerationWords.same_limit
#print axioms TargetGenerationWords.central
