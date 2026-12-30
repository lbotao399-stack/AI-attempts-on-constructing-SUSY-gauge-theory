import XuGap.SharpLowRawIterate
import XuGap.SharpLowBorel

/-!
# Iteration is measurable on the whole experiment

No branch determined by the success of the low estimate enters
the iteration, its truncation parameter, or any of its coefficients.
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {Ω E Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

theorem Borel.plus {A B : Ω → Y →ₗ[ℂ] E} (ha : Borel A) (hb : Borel B) :
    Borel (fun w => A w + B w) := by
  haveI := operator_proper Y E
  have h : Continuous (fun p : (Y →L[ℂ] E) × (Y →L[ℂ] E) => p.1+p.2) := by fun_prop
  exact h.measurable.comp (ha.prodMk hb)

theorem Borel.weights {A : Ω → Y →ₗ[ℂ] E} {σ : Ω → ℝ}
    (ha : Borel A) (hs : Measurable σ) :
    Borel (fun w => (σ w : ℂ) • A w) := by
  haveI := operator_proper Y E
  have h : Continuous (fun p : ℝ × (Y →L[ℂ] E) => (p.1:ℂ) • p.2) := by fun_prop
  exact h.measurable.comp (hs.prodMk ha)

theorem Borel.iterated {A : Ω → E →ₗ[ℂ] Y} {F : Ω → E →ₗ[ℂ] E}
    (ha : Borel A) (hf : Borel F) (j : ℕ) :
    Borel (fun w => iterate (A w) (F w) j) := by
  induction j with
  | zero =>
    change Measurable (fun _ : Ω => (0 : Y →ₗ[ℂ] E).toContinuousLinearMap)
    exact measurable_const
  | succ j ih => exact ha.adj.plus ((ha.adj.comp ha).rest.comp (hf.comp ih))

#print axioms XuGap.SharpLow.Borel.plus
#print axioms XuGap.SharpLow.Borel.weights
#print axioms XuGap.SharpLow.Borel.iterated

end XuGap.SharpLow
