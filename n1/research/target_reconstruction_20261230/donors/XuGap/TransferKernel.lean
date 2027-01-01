import Mathlib

/-!
# A smooth shell for (7.5), in the phase convention of Xu §5

The Euclidean norm measures transfer, never the Minkowski square. The
argument of Mathlib's Fourier transform is adjusted so the phase of a
positive translation is exp(i k x). The two coordinate measures agree.
-/

noncomputable section

open MeasureTheory Real

open scoped FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

abbrev Momentum := EuclideanSpace ℝ (Fin 4)

def compactSchwartz {f : Momentum → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    SchwartzMap Momentum ℂ where
  toFun := f
  smooth' := hs
  decay' k n := by
    have h : HasCompactSupport (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      (hc.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    have hi : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    obtain ⟨C,hC⟩ := h.exists_bound_of_continuous
      ((continuous_norm.pow k).mul (hs.continuous_iteratedFDeriv hi).norm)
    exact ⟨C,fun x => (le_trans (le_abs_self _) (hC x))⟩

end XuGap
