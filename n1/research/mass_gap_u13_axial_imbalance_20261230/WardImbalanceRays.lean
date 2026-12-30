import XuGap.WardImbalanceScalar
import XuGap.WardImbalanceDirection
import XuGap.WardImbalanceBounds

/-!
# Only pointwise upper bounds on the residuals are required
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def residual (A B : ℂ) (u E : ℝ) (z : ℂ) :=
  ‖Complex.exp (-(u * counter A B z)) * characteristic r m z‖ ≤ Real.exp E

def fourRays (A B : ℂ) (u E : ℝ) :=
  ∀ s : ℝ, s = goldStep ∨ s = -goldStep →
    residual r m A B u E s ∧ residual r m A B u E ((-2*s:ℝ):ℂ)

def arc (A B : ℂ) (D s : ℝ) :=
  residual r m A B 1 D (angle s) ∧ residual r m A B 1 D (angle (-s))

theorem restore {A B z : ℂ} {u E : ℝ} (h : residual r m A B u E z) :
    ‖characteristic r m z‖ ≤ Real.exp (u*(counter A B z).re + E) := by
  unfold residual at h
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul,Real.exp_neg] at h
  rw [Real.exp_add]
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h

variable (hm : 0 < m)
include hm

theorem restore_real {A B : ℂ} {s u E : ℝ} (h : residual r m A B u E s) :
    response r m s ≤ Real.exp (u*quadratic A.re B.re s + E) := by
  have hr := restore r m h
  rw [real_characteristic r m hm,Complex.norm_real,Real.norm_eq_abs,counter_real] at hr
  exact (le_abs_self _).trans hr

theorem rays_real {A B : ℂ} {u E : ℝ} (h : fourRays r m A B u E) :
    realBounds r m A.re B.re u E :=
  fun s hs => ⟨restore_real r m hm (h s hs).1,restore_real r m hm (h s hs).2⟩

#print axioms XuGap.WardImbalance.residual
#print axioms XuGap.WardImbalance.fourRays
#print axioms XuGap.WardImbalance.arc
#print axioms XuGap.WardImbalance.restore
#print axioms XuGap.WardImbalance.restore_real
#print axioms XuGap.WardImbalance.rays_real

end XuGap.WardImbalance
