import ActualOldNativeAnnularRelativeContourVariation432
import ActualOldNativeFrameInsertionChordCore432
import ActualOldNativePhysicalInputInsertion432
import ActualOldRegisteredOrdinaryInputCoreUnified432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
theorem actualOldNativeAnnularRegisteredEllRelativeVariation432
    (N M:ℕ+)[NeZero N.val][NeZero M.val]
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U:Config N.val)(w:ActualFrameInput N.val)(W Q0 Q1:Config M.val)(R:ℕ)(η Kc:ℝ)
    (hη:0<η)(hKc:0≤Kc)
    (hFour:∀z a b,|actualPhysicalFourierCoefficient
        (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)) z a b|≤
        Kc*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):
    let X0:=registeredOrdinaryInput S step row v U U W Q0 R
    let X1:=registeredOrdinaryInput S step row v (actualOldPhysicalInsertedField432 U w) U W Q1 R
    ∀f:RegisteredFace N.val,∀c:Fin 3,
      ∑j:RegisteredFace N.val×Fin 3,|X1.ell (f,c) j-X0.ell (f,c) j|≤
        (Fintype.card (HistTwo×Fin 3):ℝ)*(Kc*(8/η)*‖w‖)*actualOldNativeLiftGeom432 (η/2):=by
  intro X0 X1 f c
  let T:=restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
  let U1:=actualOldPhysicalInsertedField432 U w
  let H:=fun z:LiftVector=>Kc*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
  let J:=fun z:LiftVector=>4*‖w‖*(actualOrdinaryEllCoverLength432 z:ℝ)
  let C:=Kc*(8/η)*‖w‖
  have hδ(e:Link N.val):actualOldNativeRelativeChord432 (U1 e) (U e)≤2*‖w‖:=by
    unfold U1 actualOldNativeRelativeChord432 actualOldPhysicalInsertedField432
    rw [mul_assoc,mul_inv_cancel, mul_one]
    refine (actualOldNativeFrameInsertionChord432 _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
    intro c
    exact norm_le_pi_norm w (e,c)
  have hH0:∀z,0≤H z:=fun z=>by unfold H;positivity
  have hJ0:∀z,0≤J z:=fun z=>by unfold J;positivity
  have hdom(z:LiftVector):H z*J z≤C*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    let d:ℝ:=actualOrdinaryEllCoverLength432 z
    let q:=Real.exp (-(η/2)*d)
    have hq:0<q:=Real.exp_pos _
    have he:Real.exp ((η/2)*d)*q=1:=by
      unfold q
      rw [←Real.exp_add,show (η/2)*d+ -(η/2)*d=0 by ring,Real.exp_zero]
    have hd:(η/2)*d*q≤1:=by
      rw [←he]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((η/2)*d)]) hq.le
    have hd':d*q≤2/η:=by
      apply (le_div_iff₀ hη).2
      nlinarith only [hd]
    have hq2:Real.exp (-η*d)=q*q:=by unfold q;rw [←Real.exp_add];congr 1;ring
    change Kc*Real.exp (-η*d)*(4*‖w‖*d)≤C*q
    rw [hq2]
    unfold C
    calc
      _=Kc*4*‖w‖*(d*q)*q:=by ring
      _≤Kc*4*‖w‖*(2/η)*q:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd' (by positivity)) hq.le
      _=_:=by ring
  have hS:=actualOldNativeExponentialLiftSummable432 (η/2) C (by positivity)
  have hs:Summable (fun z=>H z*J z):=Summable.of_nonneg_of_le (fun z=>mul_nonneg (hH0 z) (hJ0 z)) hdom hS
  have hp(z:LiftVector)(cb:Fin 3):
      |gaugeTransportEntry U1 f.1 (canonicalRoute z) c cb-
        gaugeTransportEntry U f.1 (canonicalRoute z) c cb|≤J z:=by
    have h:=actualOldNativeAnnularRelativePathEntry432 U1 U f.1 (canonicalRoute z) c cb (2*‖w‖) hδ
    rw [canonicalRoute_length] at h
    apply h.trans
    unfold J actualOrdinaryEllCoverLength432
    ring_nf <;> exact le_rfl
  have hrow:=actualOldNativeAnnularRelativeContourRows432 T U1 U R f.1 f.2 c H J hs hH0 hJ0
    (fun z b=>hFour z f.2 b) hp
  have hsum:=hs.tsum_le_tsum hdom hS
  rw [actualOldNativeExpLiftMass432 (η/2) C (by positivity)] at hsum
  have hh:=hrow.trans (mul_le_mul_of_nonneg_left hsum (by positivity:0≤(Fintype.card (HistTwo×Fin 3):ℝ)))
  refine le_trans ?_ (hh.trans_eq ?_)
  · exact le_of_eq (Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ (fun j=>rfl))
  · unfold C
    ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRegisteredEllRelativeVariation432
