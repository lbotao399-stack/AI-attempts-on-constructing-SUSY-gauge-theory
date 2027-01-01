import TargetBareDifferences.TestAction

/-! Measurements for the three remaining uses of d. All derivatives have been moved to the test in the indicated slot. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology TargetProductBridge
open scoped SchwartzMap ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W' : Word V → ℂ} {d : Fin 4 → V →ₗ[ℂ] V}
open Complex

omit [Module ℂ V] in
theorem same_place {a b : Word V} {t : Test} {x : V}
    (h : Disjoined (a ++ (x,t) :: b)) (y : V) :
    Disjoined (a ++ (y,t) :: b) := by
  obtain ⟨k,i,u,g,eq⟩ := ordered a b
  rw [← eq x t] at h
  rw [← eq y t]
  exact Bounds.disjoined_word (disjoint_supports h) _ (fun _ => Set.Subset.rfl)

theorem evaluate_move (hm : moves W' d) {a b : Word V} {t : Test} {x : V}
    (h : Disjoined (a ++ (x,t) :: b)) {L : V →ₗ[ℂ] ℂ}
    (e : ∀ v, L v = W' (a ++ (v,t) :: b)) (μ : Fin 4) (v : V) :
    L (d μ v) = -W' (a ++ (v,diffTest μ t) :: b) :=
  (e _).trans (hm _ _ _ _ h μ v)

def currentTest (U : Word V → ℂ) (M : Submodule ℂ V)
    (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) : Prop :=
  ∀ (α : Fin 4) (a b : Word V) (t : Test),
    LabelsIn M (a ++ b) → Disjoined (a ++ (0,t) :: b) →
    ∑ μ, (if μ = 3 then I else 1 : ℂ) *
      U (a ++ (j (current z y μ α),diffTest μ t) :: b) = 0

def skewTest (U : Word V → ℂ) (M : Submodule ℂ V)
    (T : Fin 4 → Fin 4 → V) (R : Fin 4 → V) : Prop :=
  ∀ μ ν (a b : Word V) (t : Test), LabelsIn M (a ++ b) → Disjoined (a ++ (0,t) :: b) →
    U (a ++ (T μ ν - T ν μ,t) :: b) +
      ∑ ρ, ∑ σ, orientation μ ν ρ σ * U (a ++ (R σ,diffTest ρ t) :: b) = 0

def mixedTest (U : Word V → ℂ) (M : Submodule ℂ V)
    (δ δstar : Fin 2 → V →ₗ[ℂ] V) : Prop :=
  ∀ α β (a b : Word V) (v : V) (t : Test), LabelsIn M (a ++ (v,t) :: b) →
    Disjoined (a ++ (v,t) :: b) →
    U (a ++ (δ α (δstar β v) + δstar β (δ α v),t) :: b) +
      (2:ℂ) * ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) *
        U (a ++ (v,diffTest μ t) :: b) = 0

end
end TargetBareDifferences

#print axioms TargetBareDifferences.same_place
#print axioms TargetBareDifferences.evaluate_move
#print axioms TargetBareDifferences.currentTest
#print axioms TargetBareDifferences.skewTest
#print axioms TargetBareDifferences.mixedTest
