import ActualOldNativeAnnularRowVariation432
import ActualOldNativeSameContourScaledWeighted432
import ActualOldNativeSameDirectionInsertionAdd432
/-! Variation of the literal original same-level transported Fourier
row under one real fine insertion arc. The simultaneous actual
weighted first-jet row estimate is used at each genuine base.
No finite-volume multiplicity and no replacement ell coefficient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators ContDiff
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem actualOldNativeSameContourInsertionSmooth432
    {n:ℕ}[NeZero n]{A B:Type}
    (T:FlatSymbol A B)(U:Config n)(R:ℕ)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)
    (a:A)(b:B)(ca cb:Fin 3):
    ContDiffAt ℝ 1 (fun v:ActualFrameInput n=>actualCanonicalGaugeCoefficient T
      (actualOldPhysicalInsertedField432 U v) R x y a b ca cb) 0:=by
  obtain ⟨C,D,hC,hD,hP⟩:=actualOldNativeGaugeTransportScaledJet432 1
  let f:(Fin 4→Fin (2*R+1))→ActualFrameInput n→ℝ:=fun u v=>
    let z:=boundedLiftVector R u
    if (canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y then
      actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry
        (actualOldPhysicalInsertedField432 U v) x (canonicalRoute z) ca cb else 0
  have hf:∀u,ContDiffAt ℝ 1 (f u) 0:=by
    intro u
    let z:=boundedLiftVector R u
    change ContDiffAt ℝ 1 (fun v:ActualFrameInput n=>if (canonicalRoute z).length≤R ∧ endSigned x (canonicalRoute z)=y then
      actualPhysicalFourierCoefficient T z a b*gaugeTransportEntry
        (actualOldPhysicalInsertedField432 U v) x (canonicalRoute z) ca cb else 0) 0
    split
    · apply contDiffAt_const.mul
      have hp:ContDiffAt ℝ 1 (fun v:ActualFrameInput n=>gaugeTransportEntry
        (actualOldPhysicalInsertedField432 U ((1:ℝ)•v)) x (canonicalRoute z) ca cb) 0:=
        ((hP n U x (canonicalRoute z) ca cb 1 zero_lt_one).1.of_le (by simp)).contDiffAt
      simpa only [one_smul] using hp
    · exact contDiffAt_const
  change ContDiffAt ℝ 1 (fun v:ActualFrameInput n=>∑u,f u v) 0
  exact ContDiffAt.sum (fun u _=>hf u)

theorem actualOldNativeAnnularSameContourVariation432:
    ∃C D:ℝ,1≤C∧1≤D∧∀(n:ℕ)[NeZero n],
      ∀(A B:Type)[Fintype A][Fintype B],
      ∀(T:FlatSymbol A B)(U:Config n)(w:ActualFrameInput n)(R:ℕ)(η Kc:ℝ),
      0<η→0≤Kc→
      (∀z a b,|actualPhysicalFourierCoefficient T z a b|≤
        Kc*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))→
      let P:=Kc*C*(3*D)*(1/(η/4))*Real.exp (η/4)*actualOldNativeLiftGeom432 (η/2)
      ∀x:XuGap.ActualFiniteSU2OverlapU01.Site n,∀a:A,∀ca:Fin 3,
        ∑y:XuGap.ActualFiniteSU2OverlapU01.Site n×B×Fin 3,
          |actualCanonicalGaugeCoefficient T (actualOldPhysicalInsertedField432 U w)
            R x y.1 a y.2.1 ca y.2.2-
            actualCanonicalGaugeCoefficient T U R x y.1 a y.2.1 ca y.2.2|≤
          (Fintype.card (B×Fin 3):ℝ)*P*‖w‖:=by
  obtain ⟨C,D,hC,hD,hprice⟩:=actualOldNativeSameContourScaledWeighted432 1
  classical
  refine ⟨C,D,hC,hD,?_⟩
  intro n _ A B _ _ T U w R η Kc hη hKc hFour P x a ca
  let F:=fun (s:ℝ) (y:XuGap.ActualFiniteSU2OverlapU01.Site n×B×Fin 3)=>
    actualCanonicalGaugeCoefficient T (actualOldPhysicalInsertedField432 U (s•w))
      R x y.1 a y.2.1 ca y.2.2
  let g:=fun (s:ℝ) (y:XuGap.ActualFiniteSU2OverlapU01.Site n×B×Fin 3) (v:ActualFrameInput n)=>
    actualCanonicalGaugeCoefficient T
      (actualOldPhysicalInsertedField432 (actualOldPhysicalInsertedField432 U (s•w)) v)
      R x y.1 a y.2.1 ca y.2.2
  let F1:=fun s y=>fderiv ℝ (g s y) 0 w
  have hsmooth(s:ℝ)(y:XuGap.ActualFiniteSU2OverlapU01.Site n×B×Fin 3):
      ContDiffAt ℝ 1 (g s y) 0:=
    actualOldNativeSameContourInsertionSmooth432 T _ R x y.1 a y.2.1 ca y.2.2
  have hDeriv(s:ℝ)(y:XuGap.ActualFiniteSU2OverlapU01.Site n×B×Fin 3):
      HasDerivAt (fun u=>F u y) (F1 s y) s:=by
    have hF:HasFDerivAt (g s y) (fderiv ℝ (g s y) 0) (0:ActualFrameInput n):=
      (hsmooth s y).differentiableAt_one.hasFDerivAt
    have hline:HasDerivAt (fun u:ℝ=>(u-s)•w) w s:=by
      have h:=((hasDerivAt_id s).sub_const s).smul_const w
      rwa [one_smul] at h
    have hF':HasFDerivAt (g s y) (fderiv ℝ (g s y) 0) ((s-s)•w):=by
      rw [sub_self,zero_smul];exact hF
    have hh:=hF'.comp_hasDerivAt s hline
    have he:(fun u:ℝ=>g s y ((u-s)•w))=(fun u:ℝ=>F u y):=by
      funext u
      unfold g F
      rw [actualOldNativeSameDirectionInsertionAdd432,sub_add_cancel]
    change HasDerivAt (fun u:ℝ=>g s y ((u-s)•w)) (F1 s y) s at hh
    rw [he] at hh
    exact hh
  have hrow(s:ℝ):
      ∑y:XuGap.ActualFiniteSU2OverlapU01.Site n×B×Fin 3,‖fderiv ℝ (g s y) 0‖≤
      (Fintype.card (B×Fin 3):ℝ)*P:=by
    have hh:=(hprice n A B T (actualOldPhysicalInsertedField432 U (s•w)) R 1 1 η 0 Kc
      le_rfl zero_lt_one hη le_rfl (by positivity) hKc hFour).1 x a ca
    simp only [one_smul,pow_one,Nat.factorial_one,Nat.cast_one,zero_mul,Real.exp_zero,mul_one,
      norm_iteratedFDeriv_one] at hh
    exact hh
  have hrow1(s:ℝ):∑y,|F1 s y|≤(Fintype.card (B×Fin 3):ℝ)*P*‖w‖:=by
    calc
      _≤∑y:XuGap.ActualFiniteSU2OverlapU01.Site n×B×Fin 3,‖fderiv ℝ (g s y) 0‖*‖w‖:=
        Finset.sum_le_sum (fun y _=>by rw [←Real.norm_eq_abs];exact (fderiv ℝ (g s y) 0).le_opNorm w)
      _=(∑y,‖fderiv ℝ (g s y) 0‖)*‖w‖:=by rw [Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right (hrow s) (norm_nonneg _)
  have hnonneg:0≤(Fintype.card (B×Fin 3):ℝ)*P*‖w‖:=
    (Finset.sum_nonneg (fun y _=>abs_nonneg (F1 0 y))).trans (hrow1 0)
  have hh:=actualOldNativeRowVariationL1_432 F F1 _ hnonneg
    (fun s _ y=>hDeriv s y) (fun s _=>hrow1 s)
  simpa only [F,one_smul,zero_smul,actualOldPhysicalInsertedFieldZero432] using hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameContourInsertionSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSameContourVariation432
