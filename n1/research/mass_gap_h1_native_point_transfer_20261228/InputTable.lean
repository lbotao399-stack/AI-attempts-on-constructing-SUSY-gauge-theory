import D4Bridge.RightTails
import XuGap.PolynomialSmear

/-! The two-index energy table smoothed in time on all input intervals
below a given level. The constants in this local approximation step
may depend on the level. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H}
    {F G : CoreField S.resolution.smooth}
    {e : GapScale} {m k : ℕ} {C K : ℝ} {D : ℝ → H →L[ℂ] H} {U : ℕ → ℝ → H →L[ℂ] H}

def tableCost (r m : ℕ) (C : ℝ) (f : TimeTest) (n : ℕ) : ℝ :=
  unitCost r m C * blockTest volume (1:ℝ) (r+m+2) f * (1+(n:ℝ))^(r+m+2)

theorem tableCost_nonneg (hC : 0 ≤ C) (r m : ℕ) (f : TimeTest) (n : ℕ) :
    0 ≤ tableCost r m C f n :=
  mul_nonneg (mul_nonneg (unitCost_nonneg r m hC) (apply_nonneg _ _)) (by positivity)

theorem table_cost (e : GapScale) (h : SliceGrowth D m C) (f : TimeTest)
    (r n : ℕ) (v : H) :
    (S.rescaledPieces e).p r ((polynomialOrbit (S:=S) e h).field.smear f
      ((S.sliceIn e n).includeBand v)) ≤ tableCost r m C f n * ‖v‖ := by
  rw [tableCost,mul_assoc _ ((1+(n:ℝ))^(r+m+2))]
  exact ((polynomialOrbit (S:=S) e h).field.energy r f _).trans
    (mul_le_mul_of_nonneg_left ((S.sliceIn e n).bound _ _)
      (mul_nonneg (unitCost_nonneg r m h.nonneg) (apply_nonneg _ _)))

def tableRight (S : JointSpectrum H) (e : GapScale) (h : SliceGrowth D m C)
    (f : TimeTest) (n : ℕ) : H →L[ℂ] H :=
  (S.resolution.smooth.subtype.comp (((polynomialOrbit (S:=S) e h).field.smear f).comp
    (S.sliceIn e n).includeBand)).mkContinuous (2 * tableCost 2 m C f n) fun v =>
      (S.rescaled_norm e _).trans ((mul_le_mul_of_nonneg_left
        (table_cost (S:=S) e h f 2 n v) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm)

theorem tableRight_tight {I : Type*} (S : JointSpectrum H) (e : GapScale)
    {Y : I → ℝ → H →L[ℂ] H} (hC : 0 ≤ C) (h : ∀ i, SliceGrowth (Y i) m C)
    (f : TimeTest) (n : ℕ) :
    outputTight (S.rescale e) (fun i => tableRight S e (h i) f n) := by
  apply third_tight (tableCost_nonneg hC 3 m f n)
  intro i v
  let u := (polynomialOrbit (S:=S) e (h i)).field.smear f ((S.sliceIn e n).includeBand v)
  refine ⟨⟨(u:H),(S.same_domain e).ge u.property⟩,rfl,?_⟩
  apply EnergyPieces.least
  intro j
  exact ((S.rescaledPieces e).dom 3 j u).trans (table_cost e (h i) f 3 n v)

#print axioms XuGap.NativeSchwartz.tableCost
#print axioms XuGap.NativeSchwartz.tableCost_nonneg
#print axioms XuGap.NativeSchwartz.table_cost
#print axioms XuGap.NativeSchwartz.tableRight
#print axioms XuGap.NativeSchwartz.tableRight_tight
end XuGap.NativeSchwartz
