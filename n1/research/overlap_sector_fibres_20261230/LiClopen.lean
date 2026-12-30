import LiSets
import LiUniform

/-!
# A continuous idempotent is a clopen characteristic function
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

theorem characteristic {X : Type} [TopologicalSpace X] (F : C(X,ℂ)) (h : F * F = F) :
    ∃ D : Set X, IsClopen D ∧ (F : X → ℂ) = D.indicator (fun _ => (1 : ℂ)) := by
  let D := {x | F x = 1}
  have v (x : X) : F x = 0 ∨ F x = 1 := by
    have e : F x * F x = F x := ContinuousMap.congr_fun h x
    exact or_iff_not_imp_left.mpr (fun k => mul_left_cancel₀ k (e.trans (mul_one _).symm))
  have d : D = {x | F x ≠ 0} := by
    ext x
    exact ⟨fun e => fun h => one_ne_zero ((show F x = 1 from e).symm.trans h),(v x).resolve_left⟩
  refine ⟨D,⟨isClosed_eq F.continuous continuous_const,?_⟩,?_⟩
  · rw [d]
    exact isOpen_ne_fun F.continuous continuous_const
  · funext x
    by_cases p : x ∈ D
    · rw [Set.indicator_of_mem p]
      exact p
    · rw [Set.indicator_of_not_mem p]
      exact (v x).resolve_right p

theorem unique_set {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    (p : FullSupport μ) {A B : Set X} (a : IsClopen A) (b : IsClopen B) (e : A =ᵐ[μ] B) :
    A = B := by
  let F : C(X,ℂ) := ⟨A.indicator (fun _ => 1),a.continuous_indicator continuous_const⟩
  let G : C(X,ℂ) := ⟨B.indicator (fun _ => 1),b.continuous_indicator continuous_const⟩
  have y : F = G := by
    apply eq_of_ae p
    filter_upwards [e] with x h
    change (x ∈ A) = (x ∈ B) at h
    by_cases u : x ∈ A <;> by_cases v : x ∈ B <;> simp [F,G,u,v] at h ⊢
  ext x
  have w := ContinuousMap.congr_fun y x
  by_cases u : x ∈ A <;> by_cases v : x ∈ B <;> simp [F,G,u,v] at w ⊢

#print axioms SectorLInfinity.characteristic
#print axioms SectorLInfinity.unique_set
end SectorLInfinity
