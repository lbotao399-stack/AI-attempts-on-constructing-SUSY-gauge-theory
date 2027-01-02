import TargetLocalWard.Equivalence

/-! It is necessary and sufficient to test four fixed profiles on one fixed observable for a patch to admit a simultaneous lift. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
open scoped Classical
variable {P : Set (Edge N)}
def direction (N : ℕ+) (i : Fin 4) : Line N := fun e => if e.2 = i then 1 else 0

theorem axis_matched (P : Set (Edge N)) (a : Fin 3) (u : Line N) :
    OnGradient P (axis a u) ↔ Matched P u := by
  constructor
  · intro h
    simpa [axis_apply] using h a
  · intro h b
    by_cases hba : a = b
    · simpa [axis_apply,hba] using h
    · exact ⟨0,fun e _ => by simp [axis_apply,hba,gradient]⟩

theorem lift_exact (P : Set (Edge N)) :
    Lifted P ↔ ∀ i, Matched P (direction N i) := by
  constructor
  · rintro ⟨l,hl⟩ i
    refine ⟨fun v => -l v i, fun e he => ?_⟩
    rw [gradient,hl e he,direction]
    ring
  · intro h
    choose p hp using h
    refine ⟨fun v i => -p i v,fun e he i => ?_⟩
    have ha := hp i e he
    rw [gradient,direction] at ha
    linarith

theorem four_tests (P : Set (Edge N)) (a : Fin 3) :
    Lifted P ↔ ∀ i : Fin 4, hess (readField (ordered N) (detector P))
      (axis a (direction N i)) (axis a (direction N i)) = 0 := by
  simp only [detects_iff,axis_matched,lift_exact]

theorem lift_universal (P : Set (Edge N)) :
    Lifted P ↔ ∀ c : Fin 3 → Fin 4 → ℝ,
      ∀ f : GaugeField N → ℝ, f 1 = 0 → PatchLaw (ordered N) P f →
        ContDiff ℝ 6 (readField (ordered N) f) →
        hess (readField (ordered N) f) (directional c) (directional c) = 0 := by
  simp only [universal_iff]
  refine ⟨fun h => directional_on h,fun h => (lift_exact P).mpr fun i => ?_⟩
  exact h (fun _ j => if j = i then 1 else 0) 0

end
end TargetLocalWard

#print axioms TargetLocalWard.direction
#print axioms TargetLocalWard.axis_matched
#print axioms TargetLocalWard.lift_exact
#print axioms TargetLocalWard.four_tests
#print axioms TargetLocalWard.lift_universal
