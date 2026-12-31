import TargetProductReadings.Singleton

/-! One-point centering in the continuum is a two-scalar condition by translation invariance. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

def CenteredPoints (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V) : Prop :=
  ∀ u : Bool, G 1 0 (fun _ => j (TargetReconstruction.unit (.bilinear u))) = 0

theorem one_constant (E : Euclidean o G) (y : Sites 1) (v : Fin 1 → V) :
    G 1 y v = G 1 0 v := by
  have hi : Function.Injective (0 : Sites 1) := fun _ _ _ => Subsingleton.elim _ _
  have he : (fun i => (0 : Sites 1) i + y 0) = y := by
    funext i
    rw [Subsingleton.elim i 0,Pi.zero_apply,zero_add]
  exact he ▸ E.translation 1 (y 0) 0 v hi

theorem scalar_center (E : Euclidean o G) (h : CenteredPoints G j)
    (l : Fin 1 → Paper.Field) (he : wordSign l = 1) (b : Factors 1) :
    target G j l (Boundary.tensor b) = 0 := by
  have hs : ∃ u : Bool, l = fun _ => Paper.Field.bilinear u := by
    have he' : gradeSign (l 0) = 1 := by simpa [wordSign,Fin.prod_univ_succ] using he
    cases h0 : l 0 with
    | bilinear u => exact ⟨u,funext fun i => (congrArg l (Subsingleton.elim i 0)).trans h0⟩
    | strength ρ σ α => norm_num [h0,gradeSign] at he'
  obtain ⟨u,rfl⟩ := hs
  have hz (y : Sites 1) : G 1 y (fun _ => j (TargetReconstruction.unit (.bilinear u))) = 0 :=
    (one_constant E y _).trans (h u)
  simp only [target,hz,mul_zero,integral_zero]

end
end TargetReconstruction.UniformOrder
