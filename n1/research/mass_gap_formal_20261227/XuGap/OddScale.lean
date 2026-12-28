import XuGap.OddClock
import XuGap.PhysicalSmear

/-!
# The odd column at a fixed scale uses only polynomial growth
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : JointSpectrum H) {r E : ℝ}
    (e : GapScale) {D : ℝ → H →L[ℂ] H} {C : ℝ} {m : ℕ}
    (b : ContDiffBump (0:Spatial)) {Ω : H} (hg : S.cut 0 Ω = Ω)

/-- No exponent-five low-energy estimate is imposed. At this fixed scale
the fifth power only compensates for the normalization in scaledTest. -/
def sliceOrigin (D : ℝ → H →L[ℂ] H) (e : GapScale) (j : ℕ) := fifth D e (1+(j:ℝ))

def oddColumnCost (A : PointForm S.resolution.pieces) (e : GapScale) :=
  fieldConstant A * 2 ^ fieldDegree A / (e:ℝ)^5

theorem sliceOrigin_growth (A : PointForm S.resolution.pieces) :
    LiftGrowth (S.cut e) (sliceOrigin (originOp A) e) (fieldDegree A)
      (oddColumnCost S A e) := by
  have he := e.property.1
  have hc := fieldConstant_nonneg A
  refine ⟨by unfold oddColumnCost; positivity,?_,?_⟩
  · simp only [sliceOrigin,fifth,Nat.cast_zero,add_zero,one_mul,mul_smul_comm,
      smul_mul_assoc,originOp,physicalPoint_nested A (le_refl (e:ℝ))]
  intro j
  rw [sliceOrigin,fifth_norm,oddColumnCost,div_mul_eq_mul_div,mul_assoc,← mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (physicalPoint_bound A (by positivity) _).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [e.property.2,Nat.cast_nonneg (α := ℝ) j] : 1+(1+(j:ℝ))*e ≤ 2*(1+(j:ℝ))) _) hc

theorem spatialAverage_right (D : ℝ → H →L[ℂ] H) (j : ℕ) (t : ℝ) :
    spatialAverage S D b e j 0 t * S.cut e = spatialAverage S D b e j 0 t := by
  let L := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (S.cut e)
  change L (spatialAverage S D b e j 0 t) = _
  rw [spatialAverage,← L.integral_comp_comm (spatialAverage_integrable S D b e j 0 t)]
  apply integral_congr_ae
  filter_upwards with x
  rw [L.map_smul_of_tower (b.normed volume x)]
  change _ • (spatialBlock S D e j 0 t x * S.cut e) = _
  have h : S.sliceWave e 0 (-t) (-x) * S.cut e = S.sliceWave e 0 (-t) (-x) := by
    have hc : Commute (S.sliceWave e 0 (-t) (-x)) (S.cut e) :=
      S.cut_comm (scaledSymbol_bounded e 0 (-t) (-x)) e
    rw [hc.eq,S.left_unit,if_pos rfl]
  rw [spatialBlock,mul_assoc,h]

variable {S e} (w : LiftGrowth (S.cut e) (sliceOrigin D e) m C)

include w in
theorem LiftGrowth.average :
    LiftGrowth (S.cut e) (fun j => spatialAverage S D b e j 0 0) m C := by
  refine ⟨w.nonneg,?_,?_⟩
  · rw [spatialAverage_band,if_pos rfl,spatialAverage_right]
  intro j
  refine (bump_norm b (U := spatialBlock S D e j 0 0)
    (fun x _ => spatialBlock_bound S D e j 0 0 x)).trans ?_
  simpa only [Nat.cast_zero,add_zero,sliceOrigin] using w.poly j

theorem JointSpectrum.odd_block (D : ℝ → H →L[ℂ] H) (j : ℕ) (t : ℝ) :
    (S.oddCuts hg e).block (sliceOrigin D e) j t = spatialBlock S D e j 0 t 0 := by
  rw [spatialBlock,neg_zero,Nat.cast_zero,add_zero,S.slice_clock e j t 0,
    S.slice_clock_right e 0 (-t) 0,S.wave_origin,← S.rescale_band]
  change clockMotion S _ _ ((S.rescale e).resolution.band j * _ * S.cut e) t = _
  simp only [clockMotion,sliceOrigin,mul_assoc]

#print axioms XuGap.sliceOrigin_growth
#print axioms XuGap.spatialAverage_right
#print axioms XuGap.LiftGrowth.average
#print axioms XuGap.JointSpectrum.odd_block

end XuGap
