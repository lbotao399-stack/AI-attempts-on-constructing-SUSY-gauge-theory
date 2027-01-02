import ActualOldOrdinaryOriginalColumnGroupedWeak432
import ActualOldOrdinaryOriginalColumnMass432
/-! Actual variable column whole-color grouped raw/flat difference,
complete positive row and column price O(m² L^(7/2) T exp(8mLa)).
Every actual offset/order retained and unique physical endpoint.
True local plaquette condition for each origin, no independent mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalColumnGroupedPathMass432{Read:Type}(M L m:ℕ)
    (U:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0≤a)(hT:0≤T)(hL:0<L)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(y:ActualOldOrdinaryOriginalNativeSpin432 M)
    (p:ActualFirstVariablePathChoice L m)(c e:Fin 3)
    (x0:XuGap.ActualFiniteSU2OverlapU01.Site N)(hx:toNativeSite x0=x.1)
    (hBall:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite x0) (toNativeSite v)≤12*m*L+2→
      ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T):
    let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (actualOldOrdinaryOriginalTupleField432 U) cut readF a
    let Z:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (fun _=>1) cut readF a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N S Z (fun _ _=>Equiv.refl _) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF a
    R.pricedEntry x y p c e≤(if actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=
      actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2 then
      ENNReal.ofReal (((L:ℝ)*Real.sqrt L/((L:ℝ)^(4*m)*24))*(4*((12*m*L:ℕ):ℝ)^2*T)*Real.exp (a*(8*m*L))) else 0):=by
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (actualOldOrdinaryOriginalTupleField432 U) cut readF a
  let Z:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (fun _=>1) cut readF a
  let R:=actualOldOrdinaryOriginalGroupedEnd432 N S Z (fun _ _=>Equiv.refl _) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF a
  dsimp only []
  split_ifs with he
  · have hD:=actualOldOrdinaryOriginalVariableColumnGroupedWeak432 M L m U cut readF a T hT x y p c e x0 hx hBall
    have hC:‖R.coeff x y p c e‖≤((L:ℝ)*Real.sqrt L/((L:ℝ)^(4*m)*24))*(4*((12*m*L:ℕ):ℝ)^2*T):=by
      rw [←actualOldOrdinaryOriginalVariableColumnScalarNorm432 L m hL]
      exact hD
    have hr:=actualOldOrdinaryOriginalVariableColumnLength432 L m p
    have hq:(canonicalRoute (actualFirstVariableOffset L m p.1)).length=(actualOldOrdinaryOriginalVariableColumnRoute432 L m p).length:=by
      rw [actualOldOrdinaryOriginalVariableColumnRoute432,canonicalRoute_length,actualOldNativeOrderedLiftLength432]
    have hw:R.weight x y p≤Real.exp (a*(8*m*L)):=by
      change Real.exp (a*(actualOldOrdinaryOriginalVariableColumnRoute432 L m p).length)*
        Real.exp (a*(canonicalRoute (actualFirstVariableOffset L m p.1)).length)≤_
      rw [hq,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh:((actualOldOrdinaryOriginalVariableColumnRoute432 L m p).length:ℝ)≤4*m*L:=by exact_mod_cast hr
      nlinarith [mul_le_mul_of_nonneg_left hh ha]
    change ENNReal.ofReal (‖R.coeff x y p c e‖*R.weight x y p)≤_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul hC hw (R.weight_nonneg _ _ _) (by positivity)
  · unfold ActualCountableColorPath.pricedEntry actualOldOrdinaryOriginalGroupedEnd432 actualOldOrdinaryOriginalVariableColumnBank432
    dsimp only [Equiv.refl_apply]
    simp [he]

theorem actualOldOrdinaryOriginalColumnGroupedMass432{Read:Type}(M L m:ℕ)[NeZero M]
    (U:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0≤a)(hT:0≤T)(hL:0<L)(hNM:N=L*M)
    (hBall:∀x0 v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite x0) (toNativeSite v)≤12*m*L+2→
      ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(y:ActualOldOrdinaryOriginalNativeSpin432 M)(c:Fin 3):
    let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (actualOldOrdinaryOriginalTupleField432 U) cut readF a
    let Z:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (fun _=>1) cut readF a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N S Z (fun _ _=>Equiv.refl _) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF a
    let C:=ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*(4*((12*m*L:ℕ):ℝ)^2*T)*Real.exp (a*(8*m*L)))
    R.positiveRowMass x c≤C ∧ R.positiveColumnMass y c≤C:=by
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (actualOldOrdinaryOriginalTupleField432 U) cut readF a
  let Z:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (fun _=>1) cut readF a
  let R:=actualOldOrdinaryOriginalGroupedEnd432 N S Z (fun _ _=>Equiv.refl _) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF a
  let F:=ENNReal.ofReal (((L:ℝ)*Real.sqrt L/((L:ℝ)^(4*m)*24))*(4*((12*m*L:ℕ):ℝ)^2*T)*Real.exp (a*(8*m*L)))
  let G:=fun p:ActualFirstVariablePathChoice L m=>F
  have hCard:Fintype.card (ActualFirstVariablePathChoice L m)=L^(4*m)*24:=by
    simp [ActualFirstVariablePathChoice,ActualFirstVariableOffsetChoice,Fintype.card_fun,Fintype.card_perm,pow_mul,mul_comm,mul_left_comm,mul_assoc]
    rw [←pow_mul,←pow_mul,mul_comm 4 m];norm_num [Nat.factorial]
  have hsum:3*(∑'p:ActualFirstVariablePathChoice L m,G p)=ENNReal.ofReal (3*(L:ℝ)*Real.sqrt L*(4*((12*m*L:ℕ):ℝ)^2*T)*Real.exp (a*(8*m*L))):=by
    simp only [G,tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hCard]
    unfold F
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_natCast (L^(4*m)*24),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  have hb(x:ActualOldOrdinaryOriginalNativeSpin432 N)(y:ActualOldOrdinaryOriginalNativeSpin432 M)(p:ActualFirstVariablePathChoice L m)(c e:Fin 3):
      R.pricedEntry x y p c e≤(if actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=
        actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2 then G p else 0):=by
    let x0:=fromNativeSite x.1
    have hx:toNativeSite x0=x.1:=by funext i;exact fromNativeSiteCoord x.1 i
    simpa [R,S,Z,G,F] using actualOldOrdinaryOriginalColumnGroupedPathMass432 M L m U cut readF a T ha hT hL x y p c e x0 hx (hBall x0)
  constructor
  · rw [←hsum]
    change (∑'y:ActualOldOrdinaryOriginalNativeSpin432 M,∑'e:Fin 3,∑'p:ActualFirstVariablePathChoice L m,R.pricedEntry x y p c e)≤_
    apply actualOldOrdinaryEndpointUniqueMass432 _
      (fun y p=>actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=
        actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2) G
    · intro y z p hy hz
      exact Prod.ext (actualOldOrdinaryOriginalSmoothRootInjective432 N M L hL hNM (hy.1.symm.trans hz.1)) (hy.2.symm.trans hz.2)
    · intro y p e
      by_cases h:actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2
      · simpa only [if_pos h] using hb x y p c e
      · simpa only [if_neg h] using hb x y p c e
  · rw [←hsum]
    change (∑'x:ActualOldOrdinaryOriginalNativeSpin432 N,∑'e:Fin 3,∑'p:ActualFirstVariablePathChoice L m,R.pricedEntry x y p e c)≤_
    apply actualOldOrdinaryEndpointUniqueMass432 _
      (fun x p=>actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=
        actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2) G
    · intro x z p hx hz
      apply Prod.ext
      · funext i
        have he:=congrFun (hx.1.trans hz.1.symm) i
        rw [actualOldOrdinaryOriginalRouteNet432,actualOldOrdinaryOriginalRouteNet432] at he
        exact add_right_cancel he
      · exact hx.2.trans hz.2.symm
    · intro x p e
      by_cases h:actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2
      · simpa only [if_pos h] using hb x y p e c
      · simpa only [if_neg h] using hb x y p e c
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColumnGroupedPathMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColumnGroupedMass432
