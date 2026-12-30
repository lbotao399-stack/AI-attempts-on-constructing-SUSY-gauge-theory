import OsGlobalClaim

/-!
# Strong continuity from a germ at the identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem strongly_continuous {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : G →* (H ≃ₗᵢ[ℂ] H)) {f : G → H ≃ₗᵢ[ℂ] H}
    (e : (fun g => F g) =ᶠ[𝓝 1] f) (v : H) (c : ContinuousAt (fun g => f g v) 1) :
    Continuous (fun g => F g v) := by
  have at_one : ContinuousAt (fun g => F g v) 1 := by
    apply c.congr
    filter_upwards [e] with g h
    rw [h]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have c1 : ContinuousAt (fun g => F g v) (x⁻¹ * x) := by rw [inv_mul_cancel]; exact at_one
  have c2 : ContinuousAt (fun g : G => x⁻¹ * g) x := continuous_const.continuousAt.mul
    continuousAt_id
  have c3 : ContinuousAt (fun g : G => F x (F (x⁻¹*g) v)) x :=
    (F x).continuous.continuousAt.comp (c1.comp c2)
  apply c3.congr
  exact Eventually.of_forall fun g => by
    change (F x * F (x⁻¹ * g)) v = F g v
    rw [← map_mul, mul_inv_cancel_left]

#print axioms OsReflection.strongly_continuous
end OsReflection
