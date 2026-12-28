import XuGap.CompactScale
import XuGap.ShortLift

/-!
# A real approximate identity with arbitrarily short support

After this choice the half-plane argument is made in a single
supremum space. The error in the first band uses the first moment.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap InnerProductSpace ComplexConjugate
namespace XuGap

structure ShortSeed (r : ℝ) where
  f : TimeTest
  real : ∀ t, conj (f t) = f t
  mass : (∫ t, f t) = 1
  norm : (∫ t, ‖f t‖) = 1
  support : Function.support ⇑f ⊆ Metric.closedBall (0:ℝ) r

theorem timeBump_moment (b : ContDiffBump (0:ℝ)) :
    timeMoment (timeBump b) ≤ b.rOut := by
  refine (integral_mono (timeMoment_integrable _) (b.integrable_normed.mul_const b.rOut)
    ?_).trans_eq ?_
  · intro t
    change ‖t‖ * ‖(b.normed volume t : ℂ)‖ ≤ b.normed volume t * b.rOut
    rw [Complex.norm_real,Real.norm_of_nonneg (b.nonneg_normed _),mul_comm]
    by_cases hz : b.normed volume t = 0
    · simp [hz]
    have he : t ∈ Function.support (b.normed volume) := hz
    rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right] at he
    exact mul_le_mul_of_nonneg_left he.le (b.nonneg_normed _)
  · rw [integral_mul_const,b.integral_normed,one_mul]

def bumpSeed {r : ℝ} (b : ContDiffBump (0:ℝ)) (hb : b.rOut ≤ r) : ShortSeed r where
  f := timeBump b
  real t := Complex.conj_ofReal _
  mass := by
    change (∫ t, (b.normed volume t : ℂ)) = 1
    rw [integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]
  norm := by
    change (∫ t, ‖(b.normed volume t : ℂ)‖) = 1
    simp_rw [Complex.norm_real,Real.norm_of_nonneg (b.nonneg_normed _)]
    exact b.integral_normed
  support := by
    intro t ht
    have he : t ∈ Function.support (b.normed volume) :=
      fun h => ht (by change (b.normed volume t : ℂ) = 0; simp [h])
    rw [b.support_normed_eq,Metric.mem_ball] at he
    exact Metric.mem_closedBall.mpr (he.le.trans hb)

theorem short_seed {C r δ : ℝ} (hc : 0 ≤ C) (hr : 0 < r) (hd : 0 < δ) :
    ∃ u : ShortSeed r, 2*C*timeMoment u.f ≤ δ/4 := by
  let t := min r (δ/4/(1+2*C))
  have ht : 0 < t := lt_min hr (by positivity)
  have he : t*(1+2*C) ≤ δ/4 :=
    (le_div_iff₀ (by positivity : 0 < 1+2*C)).mp (min_le_right _ _)
  let b : ContDiffBump (0:ℝ) := ⟨t/2,t,by positivity,by linarith⟩
  exact ⟨bumpSeed b (min_le_left _ _),
    (mul_le_mul_of_nonneg_left (timeBump_moment b) (by positivity : 0 ≤ 2*C)).trans
      (show 2*C*t ≤ δ/4 by nlinarith)⟩

theorem ShortSeed.profile_real {r : ℝ} (u : ShortSeed r) (e : GapScale)
    (b : ContDiffBump (0:Spatial)) (t : ℝ) (x : Momentum) :
    conj (scaledTest e b u.f u.support t x) = scaledTest e b u.f u.support t x := by
  change conj (scaleProfile e b u.f t x) = scaleProfile e b u.f t x
  simp only [scaleProfile, Complex.real_smul, map_mul, Complex.conj_ofReal,u.real]

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {R : UnitResolution H} (F : ContinuumFields R ι)

theorem ContinuumFields.real_on_core {a : ι} (ha : F.conjugate a = a)
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) (gr : ∀ x, conj (g x) = g x) (w : R.smooth) :
    (F.smear a g).back w = (F.smear a g).act w := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply R.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro v
  change ⟪(v:H), ((F.smear a g).back w : H)-((F.smear a g).act w : H)⟫_ℂ = _
  rw [inner_sub_right,sub_eq_zero,← (F.smear a g).formal,← inner_conj_symm,
    F.sample a g hg,F.sample a g hg,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  have he := F.adjoint a x v w
  rw [ha] at he
  rw [map_mul,gr]
  exact congrArg (fun z => g x * z) he.symm

#print axioms XuGap.timeBump_moment
#print axioms XuGap.short_seed
#print axioms XuGap.ShortSeed.profile_real
#print axioms XuGap.ContinuumFields.real_on_core

end XuGap
