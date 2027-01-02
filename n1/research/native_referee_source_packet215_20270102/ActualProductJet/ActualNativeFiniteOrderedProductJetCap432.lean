import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! Finite ordered products of genuine norm-one matrix curves: a uniform
first and second derivative bound without an exponential factor in length.
This generic theorem is intended for the exact physical signed link word. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {f g : ℝ → A} {x : ℝ}

theorem actualNativeNormProductJetCap432
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hnf : ‖f x‖ ≤ 1) (hng : ‖g x‖ ≤ 1)
    {Bf Bg Cf Cg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hdf : ‖deriv f x‖ ≤ Bf) (hdg : ‖deriv g x‖ ≤ Bg)
    (hddf : ‖iteratedDeriv 2 f x‖ ≤ Cf) (hddg : ‖iteratedDeriv 2 g x‖ ≤ Cg) :
    ‖(f * g) x‖ ≤ 1 ∧
    ‖deriv (f * g) x‖ ≤ Bf + Bg ∧
    ‖iteratedDeriv 2 (f * g) x‖ ≤ Cf + Cg + 2 * Bf * Bg := by
  have hmul : ∀ (u v : A) {b c : ℝ}, ‖u‖ ≤ b → ‖v‖ ≤ c → 0 ≤ b →
      ‖u * v‖ ≤ b * c := by
    intro u v b c hu hv hb
    exact (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) hb)
  refine ⟨by simpa only [Pi.mul_apply,one_mul] using hmul (f x) (g x) hnf hng zero_le_one, ?_, ?_⟩
  · rw [deriv_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    have a : ‖deriv f x * g x‖ ≤ Bf := by
      simpa only [mul_one] using hmul (deriv f x) (g x) hdf hng hBf
    have b : ‖f x * deriv g x‖ ≤ Bg := by
      simpa only [one_mul] using hmul (f x) (deriv g x) hnf hdg zero_le_one
    exact (norm_add_le _ _).trans (add_le_add a b)
  · have h2 : iteratedDeriv 2 (f*g) x = f x * iteratedDeriv 2 g x +
          (deriv f x * deriv g x + deriv f x * deriv g x) +
          iteratedDeriv 2 f x * g x := by
      rw [iteratedDeriv_mul hf hg]
      norm_num [Finset.sum_range_succ,iteratedDeriv_one,Nat.choose]
      noncomm_ring
    rw [h2]
    have a := hmul (f x) (iteratedDeriv 2 g x) hnf hddg zero_le_one
    have b := hmul (deriv f x) (deriv g x) hdf hdg hBf
    have c := hmul (iteratedDeriv 2 f x) (g x) hddf hng hCf
    calc
      _ ≤ ‖f x * iteratedDeriv 2 g x‖ +
          (‖deriv f x * deriv g x‖ + ‖deriv f x * deriv g x‖) +
          ‖iteratedDeriv 2 f x * g x‖ := by
            exact (norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))) le_rfl)
      _ ≤ Cf + Cg + 2 * Bf * Bg := by nlinarith only [a,b,c]

#print axioms actualNativeNormProductJetCap432
end
end Step17Source.Occupied.Marked
