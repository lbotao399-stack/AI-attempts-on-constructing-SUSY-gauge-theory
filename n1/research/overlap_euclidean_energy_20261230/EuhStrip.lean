import EuhClaim
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Bounded uniqueness at imaginary time from one horizontal boundary
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open ChiralValues
open EuclideanEnergy Complex
namespace EuclideanHeat
variable {T : Theory}

open Asymptotics
open scoped Real

theorem peak {f : ℂ → ℂ} (d : DifferentiableOn ℂ f {z | 0 < z.im})
    (c : ContinuousOn f {z | 0 ≤ z.im}) {M : ℝ}
    (b : ∀ z, 0 < z.im → ‖f z‖ ≤ M) (h : ∀ z, z.im = 0 → f z = 0) {t : ℝ} (ht : 0 < t) :
    f (↑t * I) = 0 := by
  let l : ℂ → ℂ := fun z => 2 * ↑t * I - z
  let S := im ⁻¹' Ioo 0 (2*t)
  have a (z : ℂ) : (l z).im = 2*t - z.im := by simp [l]
  have hi (z : ℂ) (hz : z ∈ S) : 0 < (l z).im := by rw [a]; exact sub_pos.mpr hz.2
  have k : closure S ⊆ im ⁻¹' Icc 0 (2*t) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_im)
  have D : DiffContOnCl ℂ (fun z => f z * f (l z)) S := by
    refine ⟨(d.mono (fun z hz => hz.1)).mul (d.comp (f := l) (by unfold l; fun_prop) hi),?_⟩
    apply (c.mono (fun z hz => (k hz).1)).mul
    apply c.comp (show ContinuousOn l (closure S) by unfold l; fun_prop)
    intro z hz
    change 0 ≤ (l z).im
    rw [a]
    exact sub_nonneg.mpr (k hz).2
  have R := PhragmenLindelof.eq_zero_on_horizontal_strip D
    (by
      refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr (by change (0 : ℝ) < 2*t; positivity)), 0, IsBigO.of_bound (M*M) ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self S)] with z hz
      simp only [zero_mul,Real.exp_zero,norm_one,mul_one,norm_mul]
      exact mul_le_mul (b z hz.1) (b _ (hi z hz)) (norm_nonneg _)
        ((norm_nonneg _).trans (b z hz.1)))
    (fun z hz => by simp [h z hz])
    (fun z hz => by rw [h (l z) (by rw [a,hz,sub_self]),mul_zero])
  have q : (↑t * I : ℂ) ∈ im ⁻¹' Icc 0 (2*t) := by
    simp only [mem_preimage,mem_Icc,Complex.mul_I_im,ofReal_re];constructor <;> linarith
  have e := R q
  change f _ * f (l _) = 0 at e
  rw [show l (↑t * I) = ↑t * I by unfold l;ring] at e
  exact mul_self_eq_zero.mp e

#print axioms EuclideanHeat.peak
end EuclideanHeat
