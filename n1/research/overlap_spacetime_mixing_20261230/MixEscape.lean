import MixProjection
import MixReach
import MixConverse

/-!
# Spacetime mixing from uniqueness of the translation invariant ray
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem along_ultrafilter (U : PoincareRep H) {Ω : H} (p : ‖Ω‖ = 1)
    (a : ∀ x, U.trans x Ω = Ω) (q : Unique U Ω)
    {ι : Type} (F : Ultrafilter ι) {X : ι → E4}
    (h : Tendsto (fun i => ‖X i‖) (F : Filter ι) atTop) (v w : H) :
    Tendsto (fun i => ⟪w,U.trans (X i) v⟫_ℂ) (F : Filter ι) (𝓝 (⟪w,Ω⟫_ℂ * ⟪Ω,v⟫_ℂ)) := by
  obtain ⟨x,x0,b⟩ := direction F h
  obtain ⟨z,f⟩ := orbit_cluster U F X v
  have c := reach_all U z x0 (first_ray U v z f (tendsto_inv_atTop_zero.comp h) b)
  have m := projected U p a q X v z f c
  have k := (f w).star
  simpa [m,inner_smul_right,mul_comm] using k

theorem criterion : Criterion := by
  intro H _ _ _ U Ω p a
  refine ⟨fun q => ?_,from_mixing U⟩
  intro ι F X h v w
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro f hf
  exact along_ultrafilter U p a q f (h.mono_left hf) v w

#print axioms SpacetimeMixing.along_ultrafilter
#print axioms SpacetimeMixing.criterion
end SpacetimeMixing
