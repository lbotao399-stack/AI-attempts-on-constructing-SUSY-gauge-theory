import ProbeMass
import HaarVolume

/-!
# A common bound through the two ordered limits

The auxiliary period, patch, and two grid probes are fixed.
The selected cutoff filter is allowed to depend on the larger
physical period. Neither limit is interchanged with a Haar integral.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩

structure Limits (S : MagneticScales) (K : ℕ) (u : ℂ) where
  terminal : Terminal S K
  periods : Filter ℕ
  large : periods.NeBot
  unbounded : periods ≤ atTop
  cutoff : ℕ → Filter ℕ
  deep : ∀ i, (cutoff i).NeBot
  refining : ∀ i, cutoff i ≤ atTop
  Z : ℕ → ℕ → ℝ
  pair : ℕ → ℕ → ℝ
  patches : ∀ᶠ i in periods, ∀ᶠ j in cutoff i,
    Nonempty (Saturation terminal (Z i j) (pair i j))
  finite : ℕ → ℝ
  inner_limit : ∀ᶠ i in periods, Tendsto (fun j => pair i j / Z i j)
    (cutoff i) (𝓝 (finite i))
  outer_limit : Tendsto (fun i => (finite i:ℂ)) periods (𝓝 u)

variable {S : MagneticScales} {K : ℕ} {u ξ : ℂ} (L : Limits S K u)

theorem inner_bound : ∀ᶠ i in L.periods, lower S (center L.terminal) ≤ L.finite i := by
  filter_upwards [L.patches,L.inner_limit] with i h e
  letI := L.deep i
  apply ge_of_tendsto e
  filter_upwards [h] with j a
  exact saturation_ratio a.some

theorem outer_bound : lower S (center L.terminal) ≤ u.re ∧ u.im = 0 := by
  letI := L.large
  exact ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp L.outer_limit) (inner_bound L),
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp L.outer_limit)
      (tendsto_const_nhds (x := (0:ℝ)))⟩

theorem scalar_bound (h : u = ξ * (profiles S K:ℂ)) :
    0 < lower S (center L.terminal) / profiles S K ∧ lower S (center L.terminal) / profiles S K ≤ ξ.re ∧ ξ.im = 0 := by
  have p := profiles_positive S (frequency_positive L.terminal)
  obtain ⟨a,b⟩ := outer_bound L
  have a := a.trans_eq (congrArg Complex.re h)
  rw [h] at b
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,sub_zero] at a b
  exact ⟨div_pos (lower_positive S (center L.terminal)) p, (div_le_iff₀ p).mpr a,
    (mul_eq_zero.mp b).resolve_right p.ne'⟩

def quotientBound (S : MagneticScales) : ℝ := S.volume * margin S / S.upper

theorem price_positive (S : MagneticScales) : 0 < quotientBound S :=
  div_pos (mul_pos S.volume_pos (margin_positive S)) S.hu

theorem price_le (S : MagneticScales) (V : Config S.n) (hc : S.c ≤ 1/5832) :
    quotientBound S ≤ lower S V :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (haar_volume S V hc) (margin_positive S).le) S.hu.le

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.inner_bound
#print axioms XuGap.MagneticGrid.outer_bound
#print axioms XuGap.MagneticGrid.scalar_bound
#print axioms XuGap.MagneticGrid.price_positive
#print axioms XuGap.MagneticGrid.price_le
