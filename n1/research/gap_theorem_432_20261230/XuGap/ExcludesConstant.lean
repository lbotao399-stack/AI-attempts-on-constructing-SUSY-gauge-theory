import XuGap.PointForm
import XuGap.ShellDerivative

/-!
# Excluding nonzero constants under uniform approximation

First remove the position-space cutoff of a fixed Schwartz
smear. A separate uniform approximation will then replace
the smooth local states by the two band vectors.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def ExcludesConstant (A : Momentum → ℂ) :=
  ∀ (z : ℂ) (M : ℝ), (∀ x, ‖A x - z‖ ≤ M) → ‖z‖ ≤ M

theorem ExcludesConstant.limit {A : Momentum → ℂ} {B : ℕ → Momentum → ℂ} {δ : ℕ → ℝ}
    (h : ∀ j, ExcludesConstant (B j)) (hd : Tendsto δ atTop (𝓝 0))
    (he : ∀ j x, ‖B j x - A x‖ ≤ δ j) : ExcludesConstant A := by
  intro z M hz
  have ht : Tendsto (fun j => δ j+M) atTop (𝓝 M) := by simpa using hd.add_const M
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun j => h j z _ fun x =>
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (he j x) (hz x))

def largeBump (j : ℕ) : ContDiffBump (0 : Momentum) :=
  ⟨1+(j:ℝ),2+(j:ℝ),by positivity,by linarith⟩

def spaceWindow (f : 𝓢(Momentum, ℂ)) (j : ℕ) : CompactTransfer where
  f x := (largeBump j x : ℂ) * f x
  smooth := (Complex.ofRealCLM.contDiff.comp ((largeBump j).contDiff (n := ⊤))).mul f.smooth'
  compact := ((largeBump j).hasCompactSupport.comp_left (g := Complex.ofReal)
    (by simp)).mul_right

theorem spaceWindow_limit (f : 𝓢(Momentum, ℂ)) :
    Tendsto (fun j => ∫ y, ‖(spaceWindow f j).f y - f y‖) atTop (𝓝 0) := by
  have hi : Tendsto (fun j => ∫ y, ‖(spaceWindow f j).f y - f y‖) atTop
      (𝓝 (∫ _ : Momentum, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
    · exact fun j => (((spaceWindow f j).smooth.continuous.sub f.continuous).norm).aestronglyMeasurable
    · exact f.integrable.norm
    · intro j
      filter_upwards with y
      change ‖‖(largeBump j y : ℂ)*f y - f y‖‖ ≤ ‖f y‖
      rw [norm_norm,← sub_one_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ?_)
      have hp := (largeBump j).nonneg' y
      have hq : largeBump j y ≤ 1 := (largeBump j).le_one
      constructor <;> linarith
    · filter_upwards with y
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)] with j hj
      have h : largeBump j y = 1 := (largeBump j).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact hj.trans (le_add_of_nonneg_left zero_le_one))
      simp [spaceWindow,h]
  simpa using hi

def spaceSmear (f A : Momentum → ℂ) (τ : ℝ) (x : Momentum) :=
  ∫ y, f y * A (x + shellShift τ y)

theorem spaceSmear_int {A : Momentum → ℂ} (h : RegularBand A) (τ : ℝ)
    (f : 𝓢(Momentum, ℂ)) (x : Momentum) :
    Integrable (fun y => f y * A (x + shellShift τ y)) := by
  obtain ⟨M,hM⟩ := h.bdd
  exact smear_integrable volume f (h.cont.comp (continuous_const.add (shellShift_cont τ)))
    (fun _ => hM _)

theorem spaceSmear_schwartz {A : Momentum → ℂ} (ha : RegularBand A) (τ : ℝ)
    (h : ∀ g : CompactTransfer, ExcludesConstant (spaceSmear g.f A τ))
    (f : 𝓢(Momentum, ℂ)) : ExcludesConstant (spaceSmear f A τ) := by
  obtain ⟨M,hM⟩ := ha.bdd
  refine ExcludesConstant.limit (fun j => h (spaceWindow f j))
    (δ := fun j => (∫ y, ‖(spaceWindow f j).f y - f y‖)*M)
    (by simpa using (spaceWindow_limit f).mul_const M) ?_
  intro j x
  unfold spaceSmear
  have hj : Integrable (fun y => (spaceWindow f j).f y * A (x + shellShift τ y)) :=
    spaceSmear_int ha τ (spaceWindow f j).test x
  rw [← integral_sub hj (spaceSmear_int ha τ f x)]
  simp_rw [← sub_mul]
  have hi : Integrable (fun y => (spaceWindow f j).f y - f y) :=
    (spaceWindow f j).test.integrable.sub f.integrable
  exact convolution_L1 volume _ hi (U := fun y => A (x+shellShift τ y)) fun _ => hM _

end XuGap
