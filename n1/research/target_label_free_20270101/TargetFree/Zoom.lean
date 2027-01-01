import TargetFree.Comparison

/-! The common dilation in (9). There is no Jacobian prefactor on the test. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {a : ℝ} {f g : Test}

def coordinates (z : Space) (ha : 0 < a) : Space ≃ₜ Space :=
  (Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne'))

theorem coordinates_apply (z : Space) (ha : 0 < a) (x : Space) :
    coordinates z ha x = a⁻¹ • (x - z) := rfl

def zoom (z : Space) (ha : 0 < a) (f : Test) (h : HasCompactSupport f) : Test :=
  (h.comp_homeomorph (coordinates z ha)).toSchwartzMap
    ((f.smooth ⊤).comp (show ContDiff ℝ _ (coordinates z ha) from by
      change ContDiff ℝ _ (fun x : Space => a⁻¹ • (x - z))
      fun_prop))

theorem zoom_apply (z : Space) (ha : 0 < a) (h : HasCompactSupport f) (x : Space) :
    zoom z ha f h x = f (a⁻¹ • (x - z)) := rfl

theorem zoom_support (z : Space) (ha : 0 < a) (h : HasCompactSupport f) :
    tsupport (zoom z ha f h) = coordinates z ha ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f (coordinates z ha)

theorem zoom_separated (z : Space) (ha : 0 < a) (s : Separated f g) :
    Separated (zoom z ha f s.1) (zoom z ha g s.2.1) := by
  refine ⟨s.1.comp_homeomorph (coordinates z ha),s.2.1.comp_homeomorph (coordinates z ha),?_⟩
  intro x hx y hy
  rw [zoom_support] at hx hy
  have e := s.2.2 (coordinates z ha x) hx (coordinates z ha y) hy
  simp only [coordinates_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at e
  exact (sub_lt_sub_iff_right _).mp ((mul_lt_mul_iff_right₀ (inv_pos.mpr ha)).mp e)

end
end TargetFree

#print axioms TargetFree.coordinates
#print axioms TargetFree.coordinates_apply
#print axioms TargetFree.zoom
#print axioms TargetFree.zoom_apply
#print axioms TargetFree.zoom_support
#print axioms TargetFree.zoom_separated
