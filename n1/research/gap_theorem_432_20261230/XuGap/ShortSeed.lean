import XuGap.CompactProduct
import XuGap.CompactScale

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

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {R : UnitResolution H} (F : ContinuumFields R ι)

theorem ContinuumFields.real_on_core {a : ι} (ha : F.conjugate a = a)
    {g : SpaceTest} (hg : HasCompactSupport ⇑g) (gr : ∀ x, conj (g x) = g x) (w : R.smooth) :
    (F.smear a g).back w = (F.smear a g).act w := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply R.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro v hv
  obtain ⟨v,rfl⟩ : ∃ y : R.smooth, (y : H) = v := ⟨⟨v,hv⟩,rfl⟩

  rw [inner_sub_right,sub_eq_zero,← (F.smear a g).formal,← inner_conj_symm,
    F.sample a g hg,F.sample a g hg,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  have he := F.adjoint a x v w
  rw [ha] at he
  rw [map_mul,gr]
  exact congrArg (fun z => g x * z) he.symm

end XuGap
