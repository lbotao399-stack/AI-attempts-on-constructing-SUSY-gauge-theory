import ExactContacts.RadialDet
import ExactContacts.ChordHaar

/-!
# From a common analytic anchor to a physical integral on a fixed patch
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)
variable (W : WilsonFrame (Slot n))
open MeasureTheory Marked

attribute [local instance] linkProb

def initial (W : WilsonFrame (Slot n)) : Op n := (1/2:ℂ) • (1 + W.chir * polarity W.H)

theorem initial_eq [NeZero n] (U : Config n) : dirac W U 0 = initial W := by
  rw [dirac,center_h,initial]

theorem analytic_average {a B : ℝ} (ha : 0 < a) (hb : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] (W : WilsonFrame (Slot n)) {r : ℝ},
    Usable r → ‖slack W.H‖ ≤ 1023/1024 →
    ∀ G : Op n → ℂ, Continuous G → Differentiable ℂ G →
    (∀ D : Op n, ‖D‖ ≤ 897 → ‖G D‖ ≤ B^(n^4)) → a^(n^4) ≤ ‖G (initial W)‖ →
    ∃ t ∈ Icc (1/4:ℝ) 1, c^(n^4) * linkFraction r^(4*n^4) ≤
      ‖∫ U in patch 1 r, G (dirac W U t) ∂linkMeasure n‖ := by
  obtain ⟨c,k,y⟩ := integrated_transfer ha hb
  refine ⟨c,k,?_⟩
  intro n _ W r p e G v d b j
  have w := y ((linkMeasure n).restrict (patch 1 r)) (pow_pos (NeZero.pos n) 4)
    (fun z U => G (dirac W U z))
    (fun _ h => (v.comp_continuousOn (dirac_continuous W p e h)).aestronglyMeasurable
      (patch_measurable _ _))
    ((ae_restrict_mem (patch_measurable _ _)).mono fun U i z h =>
      ⟨(d _).comp _ (dirac_diff W p e i h),b _ (dirac_norm W p e i h)⟩) (by
        simp only [initial_eq,integral_const,norm_smul,Real.norm_of_nonneg measureReal_nonneg]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left j measureReal_nonneg)
  rw [measureReal_restrict_apply_univ,patch_count] at w
  exact w

end ExactContacts.Radial
