import OsSplit
import OsMixTimes

/-!
# Combining real time with the original spatial action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {P : ℝ≥0 → H →L[ℂ] H}
variable {V : tangent → H ≃ₗᵢ[ℂ] H} {T : ℝ → H ≃ₗᵢ[ℂ] H}

def combine (V : tangent → H ≃ₗᵢ[ℂ] H) (T : ℝ → H ≃ₗᵢ[ℂ] H) (x : E4) : H ≃ₗᵢ[ℂ] H :=
  (T (x 0)).trans (V (spatial x))

theorem combine_apply (x : E4) (v : H) : combine V T x v = V (spatial x) (T (x 0) v) := rfl

variable [CompleteSpace H]

theorem combine_spatial (r : TimeEvolution P T) (x : tangent) (v : H) :
    combine V T x v = V x v := by
  rw [combine_apply,spatial_at_space,show x.val 0 = 0 from x.property,r.zero]

omit [CompleteSpace H] in
theorem combine_temporal (z : ∀ v, V 0 v = v) :
    (fun t : ℝ => combine V T (t • EuclideanSpace.single 0 1)) = T := by
  funext t
  ext v
  rw [← time_as_smul,combine_apply,spatial_at_time,z,time_at_zero]

theorem combine_strong (r : TimeEvolution P T)
    (c : ∀ v, Continuous (fun x => V x v)) (v : H) :
    Continuous (fun x => combine V T x v) := by
  have j : Continuous (fun a : tangent × H => V a.1 a.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1 (fun x => (V x).isometry.lipschitz) c
  exact j.comp (spatial_continuous.prodMk ((r.strong v).comp time_coordinate))

theorem combine_translations (h : Heat P) (r : TimeEvolution P T)
    (z : ∀ v, V 0 v = v) (a : ∀ x y v, V (x+y) v = V x (V y v))
    (c : ∀ v, Continuous (fun x => V x v)) (m : ∀ x t v, V x (P t v) = P t (V x v)) :
    Translations P (combine V T) := by
  refine ⟨h,?_,?_,?_,combine_strong r c,?_⟩
  · rw [combine_temporal z]
    exact r
  · intro v
    rw [combine_apply,spatial_at_zero,z]
    exact r.zero v
  · intro x y v
    rw [combine_apply,combine_apply,combine_apply,spatial_add,a,PiLp.add_apply,r.add,
      time_commutes_space r m (spatial y)]
  · intro x s v
    rw [combine_apply,combine_apply,time_commutes_heat h r,m]

#print axioms OsReflection.combine
#print axioms OsReflection.combine_apply
#print axioms OsReflection.combine_spatial
#print axioms OsReflection.combine_temporal
#print axioms OsReflection.combine_strong
#print axioms OsReflection.combine_translations
end OsReflection
