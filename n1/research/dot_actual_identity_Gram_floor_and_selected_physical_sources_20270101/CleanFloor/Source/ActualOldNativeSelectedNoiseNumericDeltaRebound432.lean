import ActualOldDirectDQColorGaugeRebound432
import ActualOldNativeGaugeFaceCurlExpansionRebound432
import ActualOldNativeOriginalFlatSupportRebound432
import ActualOldNativeOriginalFlatBoundRebound432

/-! Literal original actual selected identity noise numeric row in
the same physical coefficient basis. Active complete physical
color input, actual DQ right-output inverse, same constructed
rooted reference matrix. The real weak analytic bound is the
same actual DQ branch estimate and is not a new fit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance : DecidableEq Col:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

theorem actualOldNativeActiveInputGaugeSingle432(g:Site N.val→SU2)(q:Col)(hq:q∈(Win).active)
    (c:Fin 3)(e:Link N.val):
    actualOldNativeActiveGaugeColorLinear432 N M L sites r tree g c (Pi.single q 1) e=
      actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (e,c):=by
  by_cases h:e=q.1
  · subst e
    rw [actualOldNativeActiveGaugeColorSingleAt432 N M L sites r tree g q hq]
    unfold actualOldFrameInputGauge432 actualOldRootColorRotate432 actualOldDirectFrameInput432
    rw [Finset.sum_eq_single q.2]
    · simp
    · intro d _ hd
      have hne:(q.1,d)≠q:=fun h=>hd (congrArg Prod.snd h)
      simp [hne]
    · simp
  · rw [actualOldNativeActiveGaugeColorSingleOutside432 N M L sites r tree g c q e h]
    unfold actualOldFrameInputGauge432 actualOldRootColorRotate432 actualOldDirectFrameInput432
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hne:(e,d)≠q:=fun he=>h (congrArg Prod.fst he)
    simp [hne]

theorem actualOldNativeOriginalNoiseMatrixRead432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ)(i:Col)(b:Link M.val)(c:Fin 3)(q:Col)
    (hq:q∈(Win).active):
    actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i
      (h0,.inr (b,c)) q=
      (-Real.sqrt (1/384:ℝ)*Real.sqrt κ)*∑d:Fin 3,adjColor ((g i (D b).rootL)⁻¹) c d*
        actualFirstRecordRootedBondLinear432 (D b)
          (fun e=>actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q) (e,d)):=by
  unfold actualOldNativeConstructedOriginalFlatMatrix432 actualOldLocalOutputGaugeAction432
  simp only [actualOldNativeConstructedFlatMatrix432,actualOldNativeConstructedFlatRowLinear432,if_true,
    LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,actualOldRecordRootedLinearMapApply432]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have he:(actualOldNativeActiveGaugeColorLinear432 N M L sites r tree (g i) d (Pi.single q 1))=
      (fun e=>actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q) (e,d)):=by
    funext e
    exact actualOldNativeActiveInputGaugeSingle432 N M L sites r tree (g i) q hq d e
  rw [he]
  ring

set_option maxHeartbeats 1200000 in
/-- Actual coefficient price from the complete three-color weak
branch error, not a per-column equality in the transformed frame.
The analytic Cauchy source proves the sum square on the same branch
with an adjusted fixed stage constant. -/
theorem actualOldNativeSelectedNoiseNumericDelta432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(U:Config N.val)(cd κ:ℝ)
    (i:Col)(b:Link M.val)(c:Fin 3)(q:Col)(hq:q∈(Win).active)
    (ε:ℝ)(hε:0≤ε)
    (hGauge:∀k:Fin 3,actualOldDirectReferenceDQValue432 N U (D b) k q=
      ∑d:Fin 3,adjColor ((g i (D b).rootL)⁻¹) k d*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) U)
          (actualOldProtectedRecordGauge432 N (g i) (D b))
          (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d)
    (hWeak:∑d:Fin 3,(
      actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) U)
        (actualOldProtectedRecordGauge432 N (g i) (D b))
        (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d-
      actualFirstRecordRootedBondLinear432 (D b)
        (fun e=>actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q) (e,d)))^2≤ε^2):
    |(-Real.sqrt (1/384:ℝ)*Real.sqrt κ)*actualOldDirectReferenceDQValue432 N U (D b) c q-
      actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i
        (h0,.inr (b,c)) q|≤Real.sqrt (1/384:ℝ)*Real.sqrt κ*ε:=by
  let z:=fun d:Fin 3=>
      actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) U)
        (actualOldProtectedRecordGauge432 N (g i) (D b))
        (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d-
      actualFirstRecordRootedBondLinear432 (D b)
        (fun e=>actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q) (e,d))
  let u:SU2:=(g i (D b).rootL)⁻¹
  have hs:(∑d:Fin 3,adjColor u c d*z d)^2≤ε^2:=by
    calc
      _≤∑k:Fin 3,(∑d:Fin 3,adjColor u k d*z d)^2:=
        Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ c)
      _=∑d:Fin 3,(z d)^2:=actualOldAdjColorNorm432 u z
      _≤ε^2:=hWeak
  have ha:|∑d:Fin 3,adjColor u c d*z d|≤ε:=by
    rw [←sq_abs] at hs
    nlinarith [abs_nonneg (∑d:Fin 3,adjColor u c d*z d)]
  rw [actualOldNativeOriginalNoiseMatrixRead432 N M L sites r tree D h0 g cd κ i b c q hq,hGauge]
  rw [←mul_sub]
  have he:(∑d:Fin 3,adjColor ((g i (D b).rootL)⁻¹) c d*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 (g i) U)
          (actualOldProtectedRecordGauge432 N (g i) (D b))
          (actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q)) d)-
        (∑d:Fin 3,adjColor ((g i (D b).rootL)⁻¹) c d*
        actualFirstRecordRootedBondLinear432 (D b)
          (fun e=>actualOldFrameInputGauge432 (g i) (actualOldDirectFrameInput432 N q) (e,d)))=
      ∑d:Fin 3,adjColor u c d*z d:=by
    simp [z,u,mul_sub,Finset.sum_sub_distrib]
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveInputGaugeSingle432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalNoiseMatrixRead432

#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseNumericDelta432
