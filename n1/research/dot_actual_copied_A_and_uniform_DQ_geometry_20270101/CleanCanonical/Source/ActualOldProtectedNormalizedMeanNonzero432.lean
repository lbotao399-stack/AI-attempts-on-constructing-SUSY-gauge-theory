import ActualOldDirectPredictorMeanPositive432
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Genuine nonzero original matrix mean has positive true
normalizing radius and nonzero normalized mean; no separate
actual hUnit independent from the group sample. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
noncomputable section
theorem actualOldPhysicalMeanRadiusPositive432(Q:Mat2)(hq:Q≠0):
    0<(Matrix.trace (star Q*Q)).re/2:=by
  have hn:0≤(Matrix.trace (star Q*Q)).re/2:=
    actualOldDirectMeanRadiusNonnegative432 (fun _=>Q) 0
  by_contra! h
  have he:(Matrix.trace (star Q*Q)).re=0:=by linarith
  have hsum:(∑i:Fin 2,∑j:Fin 2,((Q j i).re^2+(Q j i).im^2))=0:=by
    simpa [Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Complex.mul_re,pow_two] using he
  apply hq
  ext i j
  have ha:(Q i j).re^2+(Q i j).im^2≤(∑k:Fin 2,((Q k j).re^2+(Q k j).im^2)):=
    Finset.single_le_sum (f:=fun k:Fin 2=>(Q k j).re^2+(Q k j).im^2) (fun _ _=>by positivity) (Finset.mem_univ i)
  have hb:(∑k:Fin 2,((Q k j).re^2+(Q k j).im^2))≤
      (∑l:Fin 2,∑k:Fin 2,((Q k l).re^2+(Q k l).im^2)):=
    Finset.single_le_sum (f:=fun l:Fin 2 => (∑ k:Fin 2, ((Q k l).re^2+(Q k l).im^2))) (fun _ _=>Finset.sum_nonneg (fun _ _=>by positivity)) (Finset.mem_univ j)
  have hc:=ha.trans hb
  rw [hsum] at hc
  apply Complex.ext
  · change (Q i j).re=0
    nlinarith [sq_nonneg (Q i j).im]
  · change (Q i j).im=0
    nlinarith [sq_nonneg (Q i j).re]

theorem actualOldPhysicalNormalizedMeanNonzero432(Q:Mat2)(hq:Q≠0):
    actualFirstProtectedNormalizedMean432 Q≠0:=by
  unfold actualFirstProtectedNormalizedMean432
  have hs:((Real.sqrt ((Matrix.trace (star Q*Q)).re/2):ℝ):ℂ)≠0:=by
    exact_mod_cast (Real.sqrt_pos.2 (actualOldPhysicalMeanRadiusPositive432 Q hq)).ne'
  exact smul_ne_zero (inv_ne_zero hs) hq
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalNormalizedMeanNonzero432
