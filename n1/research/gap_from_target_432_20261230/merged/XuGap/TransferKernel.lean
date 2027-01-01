import Mathlib
import MassGapBootstrap
import XuGap.Interpolation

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

def coordinates : Momentum ≃L[ℝ] Spacetime :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

def frequencyCut : ContDiffBump (0 : Momentum) :=
  ⟨1/(2*π), 2/(2*π), by positivity, (div_lt_div_iff_of_pos_right (by positivity)).mpr
    (by norm_num)⟩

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

def transferProfile : SchwartzMap Momentum ℂ :=
  compactSchwartz (f := fun k => (frequencyCut k : ℂ))
    (Complex.ofRealCLM.contDiff.comp (frequencyCut.contDiff (n := ⊤)))
    (frequencyCut.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp))

end XuGap
