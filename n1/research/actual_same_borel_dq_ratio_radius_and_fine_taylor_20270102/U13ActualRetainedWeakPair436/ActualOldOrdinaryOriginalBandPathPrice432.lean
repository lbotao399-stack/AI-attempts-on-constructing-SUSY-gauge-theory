import ActualOldOrdinaryBandEndpointMass432
import ActualOldOrdinaryEndShellMoment432
/-! Actual signed band transport and original grouped capped error:
one complete path coefficient price with real spare Fourier decay,
true joined and canonical lengths, no absolute raw-minus-flat split. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
theorem actualOldOrdinaryBandJoinedLength432(p:ActualOldOrdinaryTwoBandPaths432):
    (actualOldOrdinaryBandJoinedRoute432 p).length=actualOrdinaryEllCoverLength432 p.1.1+
      actualOrdinaryEllCoverLength432 p.2.1:=by
  unfold actualOldOrdinaryBandJoinedRoute432
  rw [List.length_append,actualOldOrdinaryOriginalBandOrderedLength432,actualOldOrdinaryOriginalBandOrderedLength432]
theorem actualOldOrdinaryBandComparisonLength432(p:ActualOldOrdinaryTwoBandPaths432):
    (actualOldOrdinaryBandComparisonRoute432 p).length≤(actualOldOrdinaryBandJoinedRoute432 p).length:=by
  rw [actualOldOrdinaryBandComparisonRoute432,canonicalRoute_length,actualOldOrdinaryBandJoinedLength432]
  exact actualOldOrdinaryCoverLengthAdd432 p.1.1 p.2.1
theorem actualOldOrdinaryBandJoinedEndpoint432(N:ℕ)(x:Fin 4→ZMod N)(p:ActualOldOrdinaryTwoBandPaths432)(i:Fin 4):
    actualOldOrdinaryOriginalRouteEnd432 N x (actualOldOrdinaryBandJoinedRoute432 p) i=x i+(actualOldOrdinaryBandTotalLift432 p i:ZMod N):=by
  rw [actualOldOrdinaryOriginalRouteNet432,actualOldOrdinaryBandJoinedRoute432,signedNet_append]
  unfold actualOldOrdinaryOriginalBandOrderedRoute432 actualOldOrdinaryBandTotalLift432
  rw [actualOrderedLiftNet,actualOrderedLiftNet]

def actualOldOrdinaryBandTransportEnvelope432(B σ:ℝ)(p:ActualOldOrdinaryBandPath432):ℝ:=
  B/24*Real.exp (-(σ/2)*(actualOrdinaryEllCoverLength432 p.1:ℝ))
def actualOldOrdinaryBandErrorEnvelope432(B σ η K:ℝ)(p:ActualOldOrdinaryTwoBandPaths432×Fin 4):ℝ:=
  (B^2/(24:ℝ)^2*2*K*η)*
    ((1+(actualOrdinaryEllCoverLength432 p.1.1.1:ℝ))^2*Real.exp (-(σ/2)*(actualOrdinaryEllCoverLength432 p.1.1.1:ℝ)))*
    ((1+(actualOrdinaryEllCoverLength432 p.1.2.1:ℝ))^2*Real.exp (-(σ/2)*(actualOrdinaryEllCoverLength432 p.1.2.1:ℝ)))
theorem actualOldOrdinaryOriginalBandTransportPathPrice432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a B σ:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hstride:a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (x y:ActualOldOrdinaryOriginalNativeSpin432 N)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a
    A.pricedEntry x y p c e≤(if actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)=y.1
      then ENNReal.ofReal (actualOldOrdinaryBandTransportEnvelope432 B σ p) else 0):=by
  unfold ActualCountableColorPath.pricedEntry actualOldOrdinaryOriginalBandTransportBank432
  dsimp only []
  split_ifs with h
  · simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,actualOldOrdinaryOriginalPathAPNorm432,mul_one,
      show ‖(24:ℂ)‖=24 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
    have hD:0≤D:=by unfold D;positivity
    have he:Real.exp (a*stride*(actualOldOrdinaryOriginalBandOrderedRoute432 p).length)≤Real.exp (σ/2*D):=by
      rw [actualOldOrdinaryOriginalBandOrderedLength432]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hstride hD)
    have hc:‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24*
        ‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)) c e‖≤
        B/24*Real.exp (-σ*D):=by
      calc
        _≤‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24:=
          mul_le_of_le_one_right (by positivity) (actualOldOrdinaryOriginalTransportEntry432 _ _ _ _ _ _)
        _≤(B*Real.exp (-σ*D))/24:=div_le_div_of_nonneg_right (hF _ _ _) (by norm_num)
        _=_:=by ring
    calc
      _≤(B/24*Real.exp (-σ*D))*Real.exp (σ/2*D):=mul_le_mul hc he (by positivity) (by positivity)
      _=_:=by unfold actualOldOrdinaryBandTransportEnvelope432;rw [mul_assoc,←Real.exp_add];congr 2;dsimp [D];ring
  · simp
theorem actualOldOrdinaryOriginalBandErrorPathPrice432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a B σ η K:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hη:0<η)(hK:0<K)(hstride:2*a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (x y:ActualOldOrdinaryOriginalNativeSpin432 N)(p:ActualOldOrdinaryTwoBandPaths432×Fin 4)(c e:Fin 3):
    let A:=actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a
    A.pricedEntry x y p c e≤(if actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryBandJoinedRoute432 p.1)=y.1
      then ENNReal.ofReal (actualOldOrdinaryBandErrorEnvelope432 B σ η K p) else 0):=by
  unfold ActualCountableColorPath.pricedEntry actualOldOrdinaryOriginalBandErrorBank432
  dsimp only []
  split_ifs with h
  · simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,norm_pow,actualOldOrdinaryOriginalPathAPNorm432,mul_one,
      show ‖(24:ℂ)‖=24 by norm_num]
    apply ENNReal.ofReal_le_ofReal
    let D1:ℝ:=actualOrdinaryEllCoverLength432 p.1.1.1
    let D2:ℝ:=actualOrdinaryEllCoverLength432 p.1.2.1
    have hD1:0≤D1:=by unfold D1;positivity
    have hD2:0≤D2:=by unfold D2;positivity
    have hj:((actualOldOrdinaryBandJoinedRoute432 p.1).length:ℝ)=D1+D2:=by rw [actualOldOrdinaryBandJoinedLength432,Nat.cast_add]
    have hlen:((actualOldOrdinaryBandComparisonRoute432 p.1).length:ℝ)≤D1+D2:=by rw [←hj];exact_mod_cast actualOldOrdinaryBandComparisonLength432 p.1
    have he:Real.exp (a*stride*(((actualOldOrdinaryBandJoinedRoute432 p.1).length:ℝ)+
        (actualOldOrdinaryBandComparisonRoute432 p.1).length))≤Real.exp (σ/2*(D1+D2)):=by
      apply Real.exp_le_exp.mpr
      rw [hj]
      calc
        _≤a*stride*((D1+D2)+(D1+D2)):=mul_le_mul_of_nonneg_left (add_le_add_right hlen _) (by positivity)
        _=2*a*stride*(D1+D2):=by ring
        _≤_:=mul_le_mul_of_nonneg_right hstride (by positivity)
    have hcap:=actualOldOrdinaryBandCappedDifferencePrice432 N U x.1 η K hη hK p.1 c e
    rw [hj] at hcap
    have hprod:‖actualOldOrdinaryHistorySignFourier432 steps p.1.1.1 x.2 p.2‖*
      ‖actualOldOrdinaryHistorySignFourier432 steps p.1.2.1 p.2 y.2‖/(24:ℝ)^2≤
      (B*Real.exp (-σ*D1))*(B*Real.exp (-σ*D2))/(24:ℝ)^2:=
      div_le_div_of_nonneg_right (mul_le_mul (hF _ _ _) (hF _ _ _) (norm_nonneg _) (by positivity)) (by positivity)
    have hpoly:(1+D1+D2)^2≤(1+D1)^2*(1+D2)^2:=by
      rw [←mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg hD1 hD2]
    calc
      _≤(((B*Real.exp (-σ*D1))*(B*Real.exp (-σ*D2))/(24:ℝ)^2)*(2*K*η*(1+(D1+D2))^2))*Real.exp (σ/2*(D1+D2)):=by
        apply mul_le_mul _ he (by positivity) (by positivity)
        exact mul_le_mul hprod hcap (norm_nonneg _) (by positivity)
      _≤(((B*Real.exp (-σ*D1))*(B*Real.exp (-σ*D2))/(24:ℝ)^2)*(2*K*η*((1+D1)^2*(1+D2)^2)))*Real.exp (σ/2*(D1+D2)):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [add_assoc] using hpoly
      _=_:=by
        unfold actualOldOrdinaryBandErrorEnvelope432
        rw [show σ/2*(D1+D2)=σ/2*D1+σ/2*D2 by ring,Real.exp_add]
        have hh1:Real.exp (-σ*D1)*Real.exp (σ/2*D1)=Real.exp (-(σ/2)*D1):=by rw [←Real.exp_add];congr 1;ring
        have hh2:Real.exp (-σ*D2)*Real.exp (σ/2*D2)=Real.exp (-(σ/2)*D2):=by rw [←Real.exp_add];congr 1;ring
        rw [show (((B*Real.exp (-σ*D1))*(B*Real.exp (-σ*D2))/(24:ℝ)^2)*(2*K*η*((1+D1)^2*(1+D2)^2)))*(Real.exp (σ/2*D1)*Real.exp (σ/2*D2))=
          (B^2/(24:ℝ)^2*2*K*η)*((1+D1)^2*(Real.exp (-σ*D1)*Real.exp (σ/2*D1)))*((1+D2)^2*(Real.exp (-σ*D2)*Real.exp (σ/2*D2))) by ring,hh1,hh2]
  · simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandJoinedLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandComparisonLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandJoinedEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTransportPathPrice432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandErrorPathPrice432
