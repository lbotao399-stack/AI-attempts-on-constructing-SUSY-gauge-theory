import ChargeLimit.GXProduct
import ChargeLimit.GLInserts

/-! Independent real amplitudes on the two complexified Fourier waves, with arbitrary complex site phases. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
variable {f : ℂ → ℂ → ℂ} {z w a b c t : ℂ}

def pos (f : ℂ → ℂ → ℂ) (y : ℂ) := deriv (fun x => f x y) 0
def minus (f : ℂ → ℂ → ℂ) := deriv (f 0) 0
def both (f : ℂ → ℂ → ℂ) := deriv (pos f) 0

structure Local (f : ℂ → ℂ → ℂ) : Prop where
  plus : ∀ y, DifferentiableAt ℂ (fun x => f x y) 0
  neg : DifferentiableAt ℂ (f 0) 0
  mixed : DifferentiableAt ℂ (pos f) 0

lemma modulate {g : ℂ → ℂ} (h : HasDerivAt g a 0) (t : ℂ) :
    HasDerivAt (fun x : ℝ => g (x*t)) (a*t) 0 := by
  have hv := (hasDerivAt_id' (0:ℂ)).mul_const t
  have hg : HasDerivAt g a ((0:ℂ)*t) := by simpa using h
  have hh := hg.comp (0:ℂ) hv
  simp only [Function.comp_def,one_mul] at hh
  exact (show HasDerivAt (fun x : ℂ => g (x*t)) (a*t) ((0:ℝ):ℂ) by simpa using hh).comp_ofReal

theorem Local.modulated (h : Local f) (z w : ℂ) (he : w*z = 1) :
    Data2 (fun x y : ℝ => f (y*z) (x*w)) (f 0 0) (minus f * w) (pos f 0 * z) (both f) := by
  have ha (x : ℝ) := modulate (h.plus (x*w)).hasDerivAt z
  refine ⟨by simp,?_,?_,Eventually.of_forall (fun x => (ha x).differentiableAt),?_⟩
  · simpa only [Complex.ofReal_zero,zero_mul] using! modulate h.neg.hasDerivAt w
  · simpa only [Complex.ofReal_zero,zero_mul] using! ha 0
  have hh := (modulate h.mixed.hasDerivAt w).mul_const z
  rw [mul_assoc,he,mul_one] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun x => (ha x).deriv)

end ChargeLimit.VectorLoop.FiniteDet
