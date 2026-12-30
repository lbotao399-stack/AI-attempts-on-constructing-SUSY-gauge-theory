import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Three-dimensional volume bound for spherical radial contraction
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardTaper

def volumeScale (t r : ℝ) : ℝ :=
  if r = 0 then t^3 else t * (Real.sin (t*r) / Real.sin r)^2

theorem sin_compress {r t : ℝ} (hr : 0 ≤ r) (hp : r ≤ Real.pi) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    t * Real.sin r ≤ Real.sin (t*r) := by
  simpa only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] using
    strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,Real.pi_pos.le⟩
      ⟨hr,hp⟩ (sub_nonneg.mpr h1) ht (sub_add_cancel 1 t)

theorem scale_lower {r t : ℝ} (hr : 0 ≤ r) (hp : r < Real.pi) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    t^3 ≤ volumeScale t r := by
  rw [volumeScale]
  split
  · exact le_rfl
  · rename_i hn
    have hs := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hr (Ne.symm hn)) hp
    have he := (le_div_iff₀ hs).mpr (sin_compress hr hp.le ht h1)
    exact (show t ^ 3 = t * t ^ 2 by ring).le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht he 2) ht)

theorem volume_lower {E : Type*} [Fintype E] {r t : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (hp : ∀ e, r e < Real.pi) (ht : ∀ e, 0 ≤ t e) (h1 : ∀ e, t e ≤ 1) :
    ∏ e, t e ^ 3 ≤ ∏ e, volumeScale (t e) (r e) :=
  Finset.prod_le_prod (fun e _ => pow_nonneg (ht e) 3)
    (fun e _ => scale_lower (hr e) (hp e) (ht e) (h1 e))

#print axioms XuGap.WardTaper.volumeScale
#print axioms XuGap.WardTaper.sin_compress
#print axioms XuGap.WardTaper.scale_lower
#print axioms XuGap.WardTaper.volume_lower

end XuGap.WardTaper
