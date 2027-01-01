import ActualOldRegisteredPhysicalRowsMeasurable432

/-! Exact selected six physical row energies at
registeredOrdinaryInput.eval. No independent energy
callback or positivity claim. Real clip/carry and genuine
relaxed selector remain their original Borel operations. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualPhysicalRowPriceBinding851
  ActualSixPhysicalRows851
open Set MeasureTheory scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]
variable {n m:ℕ}[NeZero n][NeZero m]
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
variable (c:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (U Ubar:Z→Config n)(V Q:Z→Config m)(R:ℕ)
variable (hU:Measurable U)(hB:Measurable Ubar)(hV:Measurable V)(hQ:Measurable Q)
local notation "D" => fun z=>(registeredOrdinaryInput S step c v (U z) (Ubar z) (V z) (Q z) R).eval
local notation "F" => RegisteredFace n
local notation "B" => RegisteredBond m
local notation "C" => RegisteredFace m
local notation "K" => RegisteredComplement m

theorem actualOldClipScalarMeasurable432(r:Z→ℝ)(c b t:ℝ)(hr:Measurable r):
    Measurable (fun z=>clipped c b t (r z)):=by
  classical
  unfold clipped
  exact ((measurable_const.mul (hr.pow 2)).div_const _).piecewise
    (measurableSet_le hr measurable_const) (measurable_const.mul hr)

theorem actualOldClampScalarMeasurable432(r:Z→ℝ)(t:ℝ)(hr:Measurable r):
    Measurable (fun z=>clamp t (r z)):=by
  classical
  unfold clamp
  exact measurable_const.piecewise (measurableSet_eq_fun hr measurable_const)
    (measurable_const.min (measurable_const.div hr))

include hV in
theorem actualOldRegisteredCarryMeasurable432(p:CC C):
    Measurable (fun z=>carry (D z) p):=by
  classical
  have he:=actualOldRegisteredCoarseCoordMeasurable432 S step c v U Ubar V Q R hV p
  by_cases h:p.2.1=0
  · simp only [carry,coarseCarry,h,if_true]
    exact (actualOldClampScalarMeasurable432 _ v.tc
      (actualOldRegisteredCoarseChordMeasurable432 S step c v U Ubar V Q R hV p.1)).mul he
  · simp only [carry,coarseCarry,h,if_false]
    exact he.piecewise
      (actualOldRegisteredCoarseMaskMeasurableSet432 S step c v U Ubar V Q R hV p.1) measurable_const

include hB hV in
theorem actualOldRegisteredPullMeasurable432(p:InputRow F B):
    Measurable (fun z=>pull (D z) p):=by
  unfold pull Matrix.mulVec dotProduct
  apply Finset.measurable_sum _
  intro q _
  exact (actualOldRegisteredMEntryMeasurable432 S step c v U Ubar V Q R hB hV p q).mul
    (actualOldRegisteredCarryMeasurable432 S step c v U Ubar V Q R hV q)

include hV in
theorem actualOldRegisteredComplMeasurable432(k:K):
    Measurable (fun z=>compl (D z) k):=by
  unfold compl Matrix.mulVec dotProduct
  apply Finset.measurable_sum _
  intro q _
  exact (actualOldRegisteredNEntryMeasurable432 S step c v U Ubar V Q R hV k q).mul
    (actualOldRegisteredCarryMeasurable432 S step c v U Ubar V Q R hV q)

include hU in
theorem actualOldRegisteredFineBaseMeasurable432(p:F):
    Measurable (fun z=>fineBase (D z) p):=by
  classical
  unfold fineBase
  apply Measurable.add
  · exact actualOldClipScalarMeasurable432 _ c.cdfine v.bf v.t
      (actualOldRegisteredFineChordMeasurable432 S step c v U Ubar V Q R hU p)
  · have hs:Measurable (fun z=>(∑a:Fin 3,((D z).fine (p,1,a))^2)/2):=
      (Finset.measurable_sum _ (fun a _=>(actualOldRegisteredFineCoordMeasurable432
        S step c v U Ubar V Q R hU (p,1,a)).pow 2)).div_const _
    exact hs.piecewise (actualOldRegisteredFineMaskMeasurableSet432 S step c v U Ubar V Q R hU p)
      measurable_const

include hV in
theorem actualOldRegisteredCoarseBaseMeasurable432(p:C):
    Measurable (fun z=>coarseBase (D z) p):=by
  classical
  unfold coarseBase
  apply Measurable.add
  · exact actualOldClipScalarMeasurable432 _ c.cdout v.bc v.tc
      (actualOldRegisteredCoarseChordMeasurable432 S step c v U Ubar V Q R hV p)
  · have hs:Measurable (fun z=>(∑a:Fin 3,((D z).coarse (p,1,a))^2)/2):=
      (Finset.measurable_sum _ (fun a _=>(actualOldRegisteredCoarseCoordMeasurable432
        S step c v U Ubar V Q R hV (p,1,a)).pow 2)).div_const _
    exact hs.piecewise (actualOldRegisteredCoarseMaskMeasurableSet432 S step c v U Ubar V Q R hV p)
      measurable_const

include hV hQ in
theorem actualOldRegisteredNoiseBaseMeasurable432(p:B):
    Measurable (fun z=>noiseBase (D z) p):=
  (measurable_const.mul ((actualOldRegisteredNoiseChordMeasurable432
    S step c v U Ubar V Q R hV hQ p).pow 2)).div_const _

include hU hB hV in
theorem actualOldRegisteredFineEnergyMeasurable432(p:F):
    Measurable (fun z=>fineEnergy (D z) p):=by
  unfold fineEnergy
  apply Measurable.add
  · apply Measurable.sub
    · exact actualOldRegisteredFineBaseMeasurable432 S step c v U Ubar V Q R hU p
    · apply Finset.measurable_sum _;intro i _
      apply Finset.measurable_sum _;intro a _
      exact (actualOldRegisteredPullMeasurable432 S step c v U Ubar V Q R hB hV (.inl (p,i,a))).mul
        (actualOldRegisteredFineCoordMeasurable432 S step c v U Ubar V Q R hU (p,i,a))
  · apply Measurable.div_const
    apply Finset.measurable_sum _;intro i _
    apply Finset.measurable_sum _;intro a _
    exact (actualOldRegisteredPullMeasurable432 S step c v U Ubar V Q R hB hV (.inl (p,i,a))).pow 2

include hB hV hQ in
theorem actualOldRegisteredNoiseEnergyMeasurable432(p:B):
    Measurable (fun z=>noiseEnergy (D z) p):=by
  unfold noiseEnergy
  apply Measurable.add
  · apply Measurable.sub
    · exact actualOldRegisteredNoiseBaseMeasurable432 S step c v U Ubar V Q R hV hQ p
    · apply Finset.measurable_sum _;intro a _
      exact (actualOldRegisteredPullMeasurable432 S step c v U Ubar V Q R hB hV (.inr (p,a))).mul
        (actualOldRegisteredNoiseCoordMeasurable432 S step c v U Ubar V Q R hV hQ (p,a))
  · apply Measurable.div_const
    apply Finset.measurable_sum _;intro a _
    exact (actualOldRegisteredPullMeasurable432 S step c v U Ubar V Q R hB hV (.inr (p,a))).pow 2

include hV in
theorem actualOldRegisteredCoarseEnergyMeasurable432(p:C):
    Measurable (fun z=>coarseEnergy (D z) p):=by
  unfold coarseEnergy
  apply Measurable.sub
  · apply Measurable.sub
    · apply Finset.measurable_sum _;intro i _
      apply Finset.measurable_sum _;intro a _
      exact (actualOldRegisteredCarryMeasurable432 S step c v U Ubar V Q R hV (p,i,a)).mul
        (actualOldRegisteredCoarseCoordMeasurable432 S step c v U Ubar V Q R hV (p,i,a))
    · apply Measurable.div_const
      apply Finset.measurable_sum _;intro i _
      apply Finset.measurable_sum _;intro a _
      exact (actualOldRegisteredCarryMeasurable432 S step c v U Ubar V Q R hV (p,i,a)).pow 2
  · exact actualOldRegisteredCoarseBaseMeasurable432 S step c v U Ubar V Q R hV p

include hU hV hQ in
theorem actualOldRegisteredEAllMeasurable432(p:InputRow F B):
    Measurable (fun z=>eAll (D z) p):=by
  cases p with
  | inl p=>exact actualOldRegisteredFineCoordMeasurable432 S step c v U Ubar V Q R hU p
  | inr p=>exact actualOldRegisteredNoiseCoordMeasurable432 S step c v U Ubar V Q R hV hQ p

include hU hB hV hQ in
theorem actualOldRegisteredMismatchEnergyMeasurable432(p:C):
    Measurable (fun z=>mismatchEnergy (D z) p):=by
  unfold mismatchEnergy Matrix.mulVec dotProduct
  apply Finset.measurable_sum _;intro i _
  apply Finset.measurable_sum _;intro a _
  apply (actualOldRegisteredCarryMeasurable432 S step c v U Ubar V Q R hV (p,i,a)).mul
  apply Measurable.sub
  · apply Finset.measurable_sum _;intro q _
    exact (actualOldRegisteredMEntryMeasurable432 S step c v U Ubar V Q R hB hV q (p,i,a)).mul
      (actualOldRegisteredEAllMeasurable432 S step c v U Ubar V Q R hU hV hQ q)
  · exact actualOldRegisteredCoarseCoordMeasurable432 S step c v U Ubar V Q R hV (p,i,a)

include hV in
theorem actualOldRegisteredComplementEnergyMeasurable432(p:K):
    Measurable (fun z=>complementEnergy (D z) p):=
  ((actualOldRegisteredComplMeasurable432 S step c v U Ubar V Q R hV p).pow 2).div_const _

include hB hV in
theorem actualOldRegisteredDefectMatrixMeasurable432(a b:CC C):
    Measurable (fun z=>defectMatrix (D z) a b):=by
  unfold defectMatrix
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply]
  apply Measurable.sub
  · apply Measurable.sub measurable_const
    apply Finset.measurable_sum _;intro p _
    exact (actualOldRegisteredMEntryMeasurable432 S step c v U Ubar V Q R hB hV p a).mul
      (actualOldRegisteredMEntryMeasurable432 S step c v U Ubar V Q R hB hV p b)
  · apply Finset.measurable_sum _;intro p _
    exact (actualOldRegisteredNEntryMeasurable432 S step c v U Ubar V Q R hV p a).mul
      (actualOldRegisteredNEntryMeasurable432 S step c v U Ubar V Q R hV p b)

include hB hV in
theorem actualOldRegisteredDefectEnergyMeasurable432(p:C):
    Measurable (fun z=>defectEnergy (D z) p):=by
  unfold defectEnergy Matrix.mulVec dotProduct
  apply Measurable.div_const
  apply Finset.measurable_sum _;intro i _
  apply Finset.measurable_sum _;intro a _
  apply (actualOldRegisteredCarryMeasurable432 S step c v U Ubar V Q R hV (p,i,a)).mul
  apply Finset.measurable_sum _;intro q _
  exact (actualOldRegisteredDefectMatrixMeasurable432 S step c v U Ubar V Q R hB hV (p,i,a) q).mul
    (actualOldRegisteredCarryMeasurable432 S step c v U Ubar V Q R hV q)

end
end Step17Source.Occupied.HardTwo
