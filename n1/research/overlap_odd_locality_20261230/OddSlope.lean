import OddLine

/-!
# Differentiating a translated field on a fixed smooth vector
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open scoped GoT.LineDeriv
open CurrentBalance GoT.Deriv

theorem slide_test (x y : E4) (f : Test) : tr x (tr y f) = tr (x+y) f := by
  ext z
  simp [sub_sub]

theorem slope_zero (d : Data T) (W : T.L) (g : Test) (v : T.U.smooth) (e : E4) :
    HasDerivAt (fun r : ℝ => (T.field W (tr (r • e) g) v : T.H))
      (-(T.field W (∂_{e} g) v : T.H)) 0 := by
  let L : Test →ₗ[ℂ] T.H := T.U.smooth.subtype ∘ₗ (LinearMap.applyₗ v) ∘ₗ T.field W
  obtain ⟨N, hN⟩ := d.field_bound W
  obtain ⟨C, S, b⟩ := hN 0
  refine hasDerivAt_tr L S (C * ‖(T.U.energy (0+N) v : T.H)‖) ?_ g e
  intro f
  have m := b f v
  rw [show T.U.energy 0 = 1 from pow_zero _] at m
  exact m.trans (le_of_eq (by ring))

theorem slope (d : Data T) (W : T.L) (g : Test) (v : T.U.smooth) (e : E4) (t : ℝ) :
    HasDerivAt (fun r : ℝ => (T.field W (tr (r • e) g) v : T.H))
      (-(T.field W (∂_{e} (tr (t • e) g)) v : T.H)) t := by
  have z := (slope_zero d W (tr (t • e) g) v e)
  rw [← sub_self t] at z
  simpa only [slide_test, ← add_smul, sub_add_cancel, zero_add, Function.comp_def] using z.comp_sub_const t t

#print axioms OddLocal.slide_test
#print axioms OddLocal.slope_zero
#print axioms OddLocal.slope
end OddLocal
