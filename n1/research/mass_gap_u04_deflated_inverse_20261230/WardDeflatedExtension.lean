import XuGap.WardDeflatedComparison
import XuGap.WardGramMoment

/-!
# A continuous inverse on the compact link space at the original positive mass
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1AdmittedPolarityU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {n : ℕ} [NeZero n] (β m : ℝ)

def base (U : Config n) :=
  ((Real.sqrt (1-m^2):ℝ):ℂ) • orderedMatrix (majoranaExtension U 0)

def lifted (b : ℝ) (U : Config n) := ((b^2:ℝ):ℂ) • (smooth (base m U) 1 m)⁻¹

theorem base_continuous : Continuous (base (n := n) m) := by
  apply continuous_const.smul
  apply continuous_matrix
  intro i j
  change Continuous fun U : Config n =>
    majoranaExtension U 0 ((slotOrder n).symm i) ((slotOrder n).symm j)
  exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous 0))

theorem lifted_continuous (hm : 0 < m) (b : ℝ) : Continuous (lifted (n := n) m b) := by
  have h : Continuous fun U : Config n => smooth (base m U) 1 m :=
    (((base_continuous _).matrix_conjTranspose.mul (base_continuous _)).pow 1).add continuous_const
  apply continuous_const.smul
  apply continuous_iff_continuousAt.mpr
  intro U
  apply (continuousAt_matrix_inv _ _).comp h.continuousAt
  rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (smooth_det _ _ _ hm)

theorem on_gauge (hm : 0 < m) (hu : m ≤ 1) (b : ℝ) (U : Config n)
    (hg : gaugeDensity β U ≠ 0) : lifted m b U = resolvent (kernel U m) b := by
  have he : base m U = ((Real.sqrt (1-m^2):ℝ):ℂ) • kernel U 0 := by
    rw [base,kernel,majoranaExtension_eq_actual β 0 U (actual_slack_admitted β U hg)]
  rw [lifted,resolvent,smooth,he,pow_one,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,Complex.star_def,Complex.conj_ofReal,smul_smul,
    ← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by nlinarith : 0 ≤ 1-m^2),
    mass_gram β U m hg,add_comm]

theorem positive_level (hm : 0 < m) (hu : m ≤ 1) (U : Config n)
    (hg : gaugeDensity β U ≠ 0) (i : Fin (slotCount n)) :
    0 < levels (kernel U m) i := by
  rw [← singular_sq]
  exact pow_pos (hm.trans_le (mass_floor β U m hg hm.le hu i)) _

#print axioms XuGap.WardDeflated.base
#print axioms XuGap.WardDeflated.lifted
#print axioms XuGap.WardDeflated.base_continuous
#print axioms XuGap.WardDeflated.lifted_continuous
#print axioms XuGap.WardDeflated.on_gauge
#print axioms XuGap.WardDeflated.positive_level

end XuGap.WardDeflated
