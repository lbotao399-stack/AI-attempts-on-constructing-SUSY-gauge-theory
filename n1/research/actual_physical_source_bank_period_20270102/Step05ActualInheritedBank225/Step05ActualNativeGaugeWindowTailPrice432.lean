import Step05ActualNativeGaugePhysicalWindow432
import Step05ActualNativeRectangularWeightedAdd432

/-! Actual joint inverse weighted row/column cap pays tails outside
the true native lifted physical common window. Explicit predecessor
metric and actual cell inverse, no artificial boundary source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance gaugeWinTailN:NeZero N.val:=⟨N.ne_zero⟩
local instance gaugeWinTailM:NeZero M.val:=⟨M.ne_zero⟩
local instance gaugeWinTailMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "Y"=>RawTopOriginalGaugeSite432 N
local notation "a"=>rawTopNativeFineGaugeAnchor432 N M step.L

theorem rawTopNativeActualGaugeWeightedEntry432(A:Matrix Y Y ℝ)(ρ K:ℝ)
    (h:rawTopNativeRectCap432 a a ρ A K)(x y:Y):
    |A x y|≤K*Real.exp (-ρ*dist (a x) (a y)):=by
  have hs:rawTopNativeRectWeight432 a a ρ A x y≤K:=
    (Finset.single_le_sum (f:=fun j:Y=>rawTopNativeRectWeight432 a a ρ A x j)
      (fun j _=>by unfold rawTopNativeRectWeight432;positivity) (Finset.mem_univ y)).trans (h.2.1 x)
  unfold rawTopNativeRectWeight432 at hs
  have hg:=mul_le_mul_of_nonneg_right hs (Real.exp_pos (-ρ*dist (a x) (a y))).le
  have he:Real.exp (ρ*dist (a x) (a y))*|A x y| *Real.exp (-ρ*dist (a x) (a y))=|A x y|:=by
    rw [show Real.exp (ρ*dist (a x) (a y))*|A x y| *Real.exp (-ρ*dist (a x) (a y))=
      |A x y| *(Real.exp (ρ*dist (a x) (a y))*Real.exp (-ρ*dist (a x) (a y))) by ring,←Real.exp_add]
    rw [show ρ*dist (a x) (a y)+ -ρ*dist (a x) (a y)=0 by ring,Real.exp_zero,mul_one]
  rw [he] at hg
  exact hg

theorem rawTopNativeActualGaugeWindowTailPrice432(P:ℕ)(hP:2*P<M.val)(A:Matrix Y Y ℝ)(ρ K R:ℝ)
    (hρ:0≤ρ)(h:rawTopNativeRectCap432 a a ρ A K)(x y:Y)
    (hx:dist (0:NativeSite M.val) (a x)≤R)
    (hy:∀q:RawTopNativeGaugePhysicalWindow432 step.L P,
      rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hP q≠y):
    |A x y|≤K*Real.exp (-ρ*((P:ℝ)-R))∧|A y x|≤K*Real.exp (-ρ*((P:ℝ)-R)):=by
  have hfar:=rawTopNativeGaugePhysicalWindowOutsideFar432 (hNM:=hNM) P hP y hy
  have hd:(P:ℝ)-R≤dist (a x) (a y):=by linarith [dist_triangle (0:NativeSite M.val) (a x) (a y)]
  have he:Real.exp (-ρ*dist (a x) (a y))≤Real.exp (-ρ*((P:ℝ)-R)):=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hd hρ])
  refine ⟨(rawTopNativeActualGaugeWeightedEntry432 A ρ K h x y).trans (mul_le_mul_of_nonneg_left he h.1),?_⟩
  rw [dist_comm] at he
  exact (rawTopNativeActualGaugeWeightedEntry432 A ρ K h y x).trans (mul_le_mul_of_nonneg_left he h.1)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualGaugeWeightedEntry432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualGaugeWindowTailPrice432
