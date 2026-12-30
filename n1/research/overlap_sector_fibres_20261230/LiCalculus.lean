import LiInterval
import LiIso

/-!
# A unique isometric coordinate map preserving products, stars and order intervals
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

theorem calculus : CalculusClaim := by
  intro T s X t c y m x S g μ b i r q
  obtain ⟨J,j,l⟩ := coordinates s g μ b i r q
  have k (f : Lp ℂ ∞ μ) (B : S) : B = J f ↔ (g B : X → ℂ) =ᵐ[μ] f :=
    ⟨fun e => e.symm ▸ j f,fun h => unique_op s b r (h.trans (j f).symm)⟩
  refine ⟨J,⟨fun f => ⟨j f,J.norm_map _,k f,?_,?_,fun _ => interval s b i r (j f),?_⟩,
    ?_⟩,fun _ h => l _ (fun f => (h.1 f).1)⟩
  · intro v
    rw [eq_comm,k,map_star]
    have e : ⇑(star (g (J f))) =ᵐ[μ] fun x => conj (f x) := by
      filter_upwards [j f] with z a
      rw [ContinuousMap.star_apply,a]
      rfl
    exact ⟨fun h => h.symm.trans e,fun h => e.trans h.symm⟩
  · intro v w
    rw [eq_comm,k,map_mul]
    have e : (g (J f) * g (J v) : C(X,ℂ)) =ᵐ[μ] fun x => f x * v x := by
      filter_upwards [j f,j v] with z a d
      rw [ContinuousMap.mul_apply,a,d]
    exact ⟨fun h => h.symm.trans e,fun h => e.trans h.symm⟩
  · intro U u v w
    rw [← u.2.2]
    have e : (fun x => g (J f) x * v x) =ᵐ[μ] fun x => f x * v x := by
      filter_upwards [j f] with z a
      rw [a]
    exact ⟨fun h => h.trans e,fun h => h.trans e.symm⟩
  · intro f
    rw [eq_comm,k,map_one]
    exact ⟨fun h => h.symm,fun h => h.symm⟩

#print axioms SectorLInfinity.calculus
end SectorLInfinity
