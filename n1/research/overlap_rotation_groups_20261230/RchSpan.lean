import RchClaim

/-!
# Analytic vectors for a fixed strip width form a subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open OsReflection ConeRotation CommonTime
namespace RotationFamily
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open VirtualRotation Complex
variable {r : ℝ} {V : ℝ → H ≃ₗᵢ[ℂ] H}

theorem normalized {F : ℂ → H}
    (hf : ∀ z ∈ Tube (r/32), ∀ t : ℝ, F (z - (t:ℂ)*I) = V t (F z))
    (z : ℂ) (hz : z ∈ Tube (r/32)) : ‖F z‖ = ‖F (z.re : ℂ)‖ := by
  have a := hf z hz z.im
  rw [show z - (z.im:ℂ)*I = (z.re:ℂ) by apply sub_eq_iff_eq_add.mpr; exact (re_add_im z).symm] at a
  rw [a,LinearIsometryEquiv.norm_map]

def stripSpace (r : ℝ) (V : ℝ → H ≃ₗᵢ[ℂ] H) : Submodule ℂ H where
  carrier := {v | AnalyticVector r V v}
  zero_mem' := by
    exact ⟨fun _ => 0,differentiableOn_const _,rfl,fun _ _ _ => (map_zero _).symm,fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨F,d,h,s,-⟩ ⟨G,e,g,t,-⟩
    have y : ∀ z ∈ Tube (r/32), ∀ a : ℝ, F (z - (a:ℂ)*I) + G (z - (a:ℂ)*I) = V a (F z + G z) :=
      fun z hz a => by rw [s z hz a,t z hz a,map_add]
    exact ⟨fun z => F z + G z,d.add e,congrArg₂ (· + ·) h g,y,normalized (F := fun z => F z + G z) y⟩
  smul_mem' := by
    rintro a v ⟨F,d,h,s,-⟩
    have y : ∀ z ∈ Tube (r/32), ∀ t : ℝ, a • F (z - (t:ℂ)*I) = V t (a • F z) :=
      fun z hz t => by rw [s z hz t,map_smul]
    exact ⟨fun z => a • F z,d.const_smul a,congrArg (a • ·) h,y,normalized (F := fun z => a • F z) y⟩

#print axioms RotationFamily.normalized
#print axioms RotationFamily.stripSpace
end RotationFamily
