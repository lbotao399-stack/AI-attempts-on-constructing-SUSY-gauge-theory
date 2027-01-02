import Step05ActualNativeDirectActualA0CellLimit432
import ActualOldNativeA0UniformContourDelta432
import Step05ActualNativeDirectCoverWeighted432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
local notation "MC" n=>n+1
local instance directActualA0WeightN(n:ℕ):NeZero (MC n):=⟨Nat.succ_ne_zero _⟩
local instance directActualA0WeightMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n)):=nativeCoarseMetric (MC n)
set_option maxHeartbeats 2000000

theorem rawTopNativeDirectA0AdmittedWeightedAbs432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ):
    let ρ:=actualOldNativeA0UniformWidth432 J step.J κmin/4
    0<ρ∧∀p:RawTopNativeDirectA0CellLabel432 step.L,∀q:Fin 4×Fin 3,
      Summable (fun z:LiftVector=>Real.exp (ρ*(rawTopNativeDirectCoverLength432 z:ℝ))*
        |rawTopNativeDirectA0CoverCoefficient432 steps step p q z|):=by
  classical
  intro ρ
  let w:=actualOldNativeA0UniformWidth432 J step.J κmin
  let η:=w/2
  have hw:0<w:=actualOldNativeA0UniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  have hη:0<η:=by dsimp [η];positivity
  have hηw:η<w:=by dsimp [η];linarith
  have hρ:0<ρ:=by dsimp [ρ,w] at *;positivity
  refine ⟨hρ,?_⟩
  intro p q
  rcases p with ⟨(⟨r,i⟩|u),c⟩|p
  · by_cases hc:c=q.2
    · let C:=Real.exp (2*w)*actualOldNativeA0UniformConstant432 J step.J κmin w*
        (∑'z:ℤ,actualHistIntegerWeight432 z)^4/(step.L:ℝ)
      have hs:Summable (fun z:LiftVector=>Real.exp (-ρ*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
        have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-ρ))
          (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ))
        convert h using 1
        funext z
        rw [←Real.exp_nat_mul]
        congr 1
        ring
      apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (hs.mul_left C)
      intro z
      have h:=actualOldNativeA0UniformLiteralFineFourier432 J steps step hA hJ hOdd hL hK hJK hKJ
        κmin hmin hκ hκs w η hη hηw le_rfl [] (by simpa using (show 2≤step.J by omega))
        (rawTopNativeDirectA0CenteredLift432 step r) z (rawTopNativeDirectA0CenteredLiftBound432 step r) i q.1
      have hC:|rawTopNativeDirectA0CoverCoefficient432 steps step (.inl (.inl (r,i),c)) q z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
        simpa [rawTopNativeDirectA0CoverCoefficient432,hc,actualOldA0OrderedFineDiff432,C] using h
      have hz:rawTopNativeDirectCoverLength432 z=actualOrdinaryEllCoverLength432 z:=rfl
      rw [hz]
      calc
        _≤Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))*(C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=
          mul_le_mul_of_nonneg_left hC (Real.exp_nonneg _)
        _=C*Real.exp (-ρ*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
          rw [show Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ))*(C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))=
            C*Real.exp (ρ*(actualOrdinaryEllCoverLength432 z:ℝ) + (-η*(actualOrdinaryEllCoverLength432 z:ℝ))) by rw [Real.exp_add];ring]
          congr 2
          unfold ρ η w
          ring
    · simp [rawTopNativeDirectA0CoverCoefficient432,hc]
  · cases u
    simp [rawTopNativeDirectA0CoverCoefficient432]
  · by_cases h:p=q
    · have he:(fun z:LiftVector=>Real.exp (ρ*(rawTopNativeDirectCoverLength432 z:ℝ))*
          |rawTopNativeDirectA0CoverCoefficient432 steps step (.inr p) q z|)=(fun z:LiftVector=>if z=0 then (1:ℝ) else 0):=by
        funext z
        by_cases hz:z=0
        · subst z
          simp [rawTopNativeDirectCoverLength432,rawTopNativeDirectA0CoverCoefficient432,h]
        · simp [rawTopNativeDirectA0CoverCoefficient432,h,hz]
      rw [he]
      apply summable_of_ne_finset_zero (s:={0})
      intro z hz
      simp at hz
      simp [hz]
    · simp [rawTopNativeDirectA0CoverCoefficient432,h]

theorem rawTopNativeDirectA0AdmittedAllCellWeighted432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ):
    ∃ρ B:ℝ,0<ρ∧0≤B∧∀n:ℕ,rawTopNativeRectCap432 Prod.fst Prod.fst ρ
      (rawTopNativeDirectA0AllCellMatrix432 steps step n) B:=by
  let ρ:=actualOldNativeA0UniformWidth432 J step.J κmin/4
  let K:=rawTopNativeDirectA0CoverCoefficient432 steps step
  have h:=rawTopNativeDirectA0AdmittedWeightedAbs432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  let B:=∑p:RawTopNativeDirectA0CellLabel432 step.L,∑q:Fin 4×Fin 3,
      ∑'z:LiftVector,Real.exp (ρ*(rawTopNativeDirectCoverLength432 z:ℝ))*|K p q z|
  refine ⟨ρ,B,h.1,?_,?_⟩
  · unfold B
    exact Finset.sum_nonneg (fun p _=>Finset.sum_nonneg (fun q _=>tsum_nonneg (fun z=>by positivity)))
  · intro n
    exact rawTopNativeDirectCoverCellWeighted432 K ρ h.1.le h.2 n
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectA0AdmittedWeightedAbs432
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectA0AdmittedAllCellWeighted432
