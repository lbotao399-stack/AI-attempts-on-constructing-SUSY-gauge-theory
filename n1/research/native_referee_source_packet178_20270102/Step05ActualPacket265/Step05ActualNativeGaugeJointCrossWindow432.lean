import Step05ActualNativeGaugeCrossWindowProduct432
import Step05ActualNativeJointPhysicalWindow432

/-! True common gauge-cell window for the rectangular L0 factors:
the intermediate index is the original gauge residue/color, while
the output column is the complete original joint tangent slot.
No period/cardinality maximum is charged for the exterior. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
variable {N M N' M':ℕ+}
local instance gaugeJointN:NeZero N.val:=⟨N.ne_zero⟩
local instance gaugeJointM:NeZero M.val:=⟨M.ne_zero⟩
local instance gaugeJointN':NeZero N'.val:=⟨N'.ne_zero⟩
local instance gaugeJointM':NeZero M'.val:=⟨M'.ne_zero⟩
local instance gaugeJointMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance gaugeJointMetric':PseudoMetricSpace (NativeSite M'.val):=nativeCoarseMetric M'.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
local notation "Y"=>RawTopOriginalGaugeSite432 N
local notation "Y'"=>RawTopOriginalGaugeSite432 N'
local notation "Z"=>RawTopOriginalJointTangent432 N M
local notation "Z'"=>RawTopOriginalJointTangent432 N' M'
local notation "a"=>rawTopNativeFineGaugeAnchor432 N M step.L
local notation "a'"=>rawTopNativeFineGaugeAnchor432 N' M' step.L
local notation "b"=>rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
local notation "b'"=>rawTopNativeJointAnchor432 (N:=N') (M:=M') step.L

theorem rawTopNativeGaugeJointCrossWindowProduct432(P:ℕ)(hn:2*P<M.val)(hm:2*P<M'.val)
    (A:Matrix Y Y ℝ)(B:Matrix Y Z ℝ)(C:Matrix Y' Y' ℝ)(D:Matrix Y' Z' ℝ)
    (ρ KA KB R E₁ E₂:ℝ)(hρ:0≤ρ)(hE₁:0≤E₁)(hE₂:0≤E₂)
    (hA:rawTopNativeRectCap432 a a ρ A KA)(hB:rawTopNativeRectCap432 a b ρ B KB)
    (hC:rawTopNativeRectCap432 a' a' ρ C KA)(hD:rawTopNativeRectCap432 a' b' ρ D KB)
    (x:RawTopNativeGaugePhysicalWindow432 step.L P)(y:Z)(y':Z')
    (hx:dist (0:NativeSite M.val) (a (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x))≤R)
    (hy:dist (0:NativeSite M'.val) (b' y')≤R)
    (hLocalX:∀w:RawTopNativeGaugePhysicalWindow432 step.L P,
      |A (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn w)-
       C (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm x) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm w)|≤E₁)
    (hLocalY:∀w:RawTopNativeGaugePhysicalWindow432 step.L P,
      |B (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn w) y-D (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm w) y'|≤E₂):
    |(A*B) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn x) y-
      (C*D) (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm x) y'|≤
        KB*(E₁+KA*Real.exp (-ρ*((P:ℝ)-R)))+KA*(E₂+KB*Real.exp (-ρ*((P:ℝ)-R))):=by
  classical
  let e:=rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn
  let f:=rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm
  let t₁:=KA*Real.exp (-ρ*((P:ℝ)-R))
  let t₂:=KB*Real.exp (-ρ*((P:ℝ)-R))
  have hA0:=rawTopNativeRectCapDowngrade432 a a ρ 0 hρ A KA hA
  have hB0:=rawTopNativeRectCapDowngrade432 a b ρ 0 hρ B KB hB
  have hC0:=rawTopNativeRectCapDowngrade432 a' a' ρ 0 hρ C KA hC
  have hD0:=rawTopNativeRectCapDowngrade432 a' b' ρ 0 hρ D KB hD
  have hTL:∀i∈(Finset.univ:Finset Y)\(Finset.univ.image e),|A (e x) i|≤t₁:=by
    intro i hi
    have hi':∀q:RawTopNativeGaugePhysicalWindow432 step.L P,e q≠i:=by
      intro q hq;exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    exact (rawTopNativeActualGaugeWindowTailPrice432 (hNM:=hNM) P hn A ρ KA R hρ hA (e x) i hx hi').1
  have hTR:∀j∈(Finset.univ:Finset Y')\(Finset.univ.image f),|D j y'|≤t₂:=by
    intro j hj
    have hj':∀q:RawTopNativeGaugePhysicalWindow432 step.L P,f q≠j:=by
      intro q hq;exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ q,hq⟩)
    have hfar:=rawTopNativeGaugePhysicalWindowOutsideFar432 (hNM:=hNM') P hm j hj'
    have hd:(P:ℝ)-R≤dist (a' j) (b' y'):=by linarith [dist_triangle (0:NativeSite M'.val) (b' y') (a' j),dist_comm (b' y') (a' j)]
    have hs:rawTopNativeRectWeight432 a' b' ρ D j y'≤KB:=
      (Finset.single_le_sum (f:=fun i:Y'=>rawTopNativeRectWeight432 a' b' ρ D i y')
        (fun i _=>by unfold rawTopNativeRectWeight432;positivity) (Finset.mem_univ j)).trans (hD.2.2 y')
    unfold rawTopNativeRectWeight432 at hs
    have hg:=mul_le_mul_of_nonneg_right hs (Real.exp_pos (-ρ*dist (a' j) (b' y'))).le
    have he:Real.exp (ρ*dist (a' j) (b' y'))*|D j y'| *Real.exp (-ρ*dist (a' j) (b' y'))=|D j y'|:=by
      rw [show Real.exp (ρ*dist (a' j) (b' y'))*|D j y'| *Real.exp (-ρ*dist (a' j) (b' y'))=
        |D j y'| *(Real.exp (ρ*dist (a' j) (b' y'))*Real.exp (-ρ*dist (a' j) (b' y'))) by ring,←Real.exp_add]
      rw [show ρ*dist (a' j) (b' y')+ -ρ*dist (a' j) (b' y')=0 by ring,Real.exp_zero,mul_one]
    rw [he] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hd hρ])) hD.1)
  exact rawTopNativeCrossWindowProductEntryPrice432 A B C D e f (e x) y (f x) y'
    KA KB E₁ E₂ t₁ t₂
    (by simpa [rawTopNativeRectWeight432] using hB0.2.2 y)
    (by simpa [rawTopNativeRectWeight432] using hC0.2.1 (f x))
    (by simpa [rawTopNativeRectWeight432] using hA0.2.1 (e x))
    (by simpa [rawTopNativeRectWeight432] using hD0.2.2 y')
    hLocalX hLocalY hTL hTR hE₁ hE₂ (mul_nonneg hA.1 (Real.exp_nonneg _)) (mul_nonneg hD.1 (Real.exp_nonneg _))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeJointCrossWindowProduct432
