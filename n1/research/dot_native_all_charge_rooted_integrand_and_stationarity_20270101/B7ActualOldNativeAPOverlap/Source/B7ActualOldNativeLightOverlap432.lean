import B7ActualOldNativeLightFrameCore432

/-! Exact original Wilson, Hermitian and totalized sign-series overlap
under the literal native slot reindex. This is pointwise algebra and
uses no additional admitted collar or Haar law. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open Matrix Complex YM YM.CF YM.Lattice YM.CF.Lat YM.CF.SU
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open B7ActualOldAuthorSiteCoordinate
open XuGap.ActualFiniteSU2OverlapU01
variable (N:Side)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem oldNativeWilsonEqual (cut:YM.Lattice.Site N)(U:Config N.val):
    oldNativeReindex N cut (wilsonX U)=
      (frame Paper.actualPortRealColorHom432 (oldNativeGauge N cut U) cut).H0:=by
  unfold wilsonX wilsonLap wilsonDiff WilsonFrame.H0 WilsonFrame.inc WilsonFrame.lap WilsonFrame.diff
  dsimp only [frame]
  simp_rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
  simp only [map_add,map_neg,map_one,map_sum,map_mul,map_sub,oldNativeReindex_real_smul,
    oldNativeReindex_star,oldNativeShiftEqual,oldNativeSpinEqual]
  rfl

theorem oldNativeHermitianEqual (cut:YM.Lattice.Site N)(U:Config N.val):
    oldNativeReindex N cut (wilsonH U)=
      (frame Paper.actualPortRealColorHom432 (oldNativeGauge N cut U) cut).H:=by
  unfold wilsonH WilsonFrame.H chir
  rw [map_mul,oldNativeSpinEqual,oldNativeWilsonEqual]
  rfl

theorem oldNativeCoeffEqual (k:ℕ):signCoeff k=YM.CF.SignScalar.c k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [signCoeff,YM.CF.SignScalar.c,ih]

theorem oldNativeSlackEqual (cut:YM.Lattice.Site N)(A:XuGap.ActualFiniteSU2OverlapU01.Op N.val):
    oldNativeReindex N cut (XuGap.ActualFiniteSU2OverlapU01.slack A)=
      YM.CF.slack (oldNativeReindex N cut A):=by
  unfold XuGap.ActualFiniteSU2OverlapU01.slack YM.CF.slack
  rw [map_sub,map_one]
  change _=1-(1/256:ℝ) • (oldNativeReindex N cut A)^2
  rw [←map_pow]
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    congrArg (fun M:YM.CF.Op (Tx N (Fin 3))=>1-M) (oldNativeReindex_real_smul N cut (1/256) (A^2))

theorem oldNativePolarityEqual (cut:YM.Lattice.Site N)(A:XuGap.ActualFiniteSU2OverlapU01.Op N.val):
    oldNativeReindex N cut (XuGap.ActualFiniteSU2OverlapU01.polarity A)=
      YM.CF.polarity (oldNativeReindex N cut A):=by
  let E:=(oldNativeReindex N cut).toLinearEquiv.toContinuousLinearEquiv
  have t (f:ℕ→XuGap.ActualFiniteSU2OverlapU01.Op N.val):
      oldNativeReindex N cut (∑' k,f k)=∑' k,oldNativeReindex N cut (f k):=E.map_tsum
  unfold XuGap.ActualFiniteSU2OverlapU01.polarity YM.CF.polarity YM.CF.rsEval YM.CF.rsTerm
  rw [map_mul,t]
  congr 1
  · simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      oldNativeReindex_real_smul N cut (1/16) A
  · congr 1
    funext k
    rw [oldNativeReindex_real_smul,map_pow,oldNativeSlackEqual,oldNativeCoeffEqual]

theorem oldNativeOverlapEqual (cut:YM.Lattice.Site N)(U:Config N.val):
    oldNativeReindex N cut (XuGap.ActualFiniteSU2OverlapU01.overlap U)=
      (frame Paper.actualPortRealColorHom432 (oldNativeGauge N cut U) cut).overlap:=by
  unfold XuGap.ActualFiniteSU2OverlapU01.overlap WilsonFrame.overlap chir
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,oldNativeReindex_real_smul,map_add,map_one,map_mul,
    oldNativeSpinEqual,oldNativePolarityEqual,oldNativeHermitianEqual]
  rfl

theorem oldNativeReindexTrace (cut:YM.Lattice.Site N)(A:XuGap.ActualFiniteSU2OverlapU01.Op N.val):
    (oldNativeReindex N cut A).trace=A.trace:=by
  change (∑i:Tx N (Fin 3),A ((oldNativeSlotEquiv N cut).symm i) ((oldNativeSlotEquiv N cut).symm i))=∑i:XuGap.ActualFiniteSU2OverlapU01.Slot N.val,A i i
  exact Equiv.sum_comp (oldNativeSlotEquiv N cut).symm (fun i=>A i i)

theorem oldNativeIndexTraceEqual (cut:YM.Lattice.Site N)(U:Config N.val):
    ((frame Paper.actualPortRealColorHom432 (oldNativeGauge N cut U) cut).chir*(1-(frame Paper.actualPortRealColorHom432 (oldNativeGauge N cut U) cut).overlap)).trace=
      ((chir:XuGap.ActualFiniteSU2OverlapU01.Op N.val)*(1-XuGap.ActualFiniteSU2OverlapU01.overlap U)).trace:=by
  rw [←oldNativeReindexTrace N cut]
  rw [map_mul,map_sub,map_one,oldNativeOverlapEqual]
  unfold chir
  rw [oldNativeSpinEqual]
  rfl
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldNativeOverlapEqual
#print axioms B7ActualOldOriginalObsGauge.oldNativeIndexTraceEqual
