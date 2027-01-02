import ActualOldOrdinaryOriginalBandEnvelopeMass432
import ActualOldOrdinaryOriginalGroupedEnd432
/-! Literal sign-transport grouped mass after an actual pathwise
weak bound on its same raw/flat bank. Polynomial route costs paid by
same displacement shell at σ/2, unique endpoint only spin×color12.
No arbitrary row/col callback; actual physical pathwise source separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {Read:Type}

theorem actualOldOrdinaryOriginalGroupedBandPathMass432(N M:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod M)×Fin 4)→SU2)(cut:Fin 4→ZMod M)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(stride:ℕ)(a B σ C:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hC:0≤C)(hstride:2*a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (site:ActualOldOrdinaryOriginalNativeSpin432 M→Fin 4→ZMod N)(Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (x y:ActualOldOrdinaryOriginalNativeSpin432 M)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3)
    (hOne:let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
      let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
      let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) site Vcolumn readF a
      ‖R.coeff x y p c e‖≤(‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24)*C*(1+(actualOrdinaryEllCoverLength432 p.1:ℝ))^2):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
    let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) site Vcolumn readF a
    R.pricedEntry x y p c e≤(if actualOldOrdinaryOriginalRouteEnd432 M x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)=y.1
      then ENNReal.ofReal ((B/24)*C*actualOldOrdinaryBandShell432 σ p.1) else 0):=by
  let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
  let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
  let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) site Vcolumn readF a
  let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
  dsimp only []
  split_ifs with he
  · have hD:0≤D:=by dsimp [D];positivity
    have hcoef:‖R.coeff x y p c e‖≤(B/24)*Real.exp (-σ*D)*C*(1+D)^2:=by
      exact hOne.trans (by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hC
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (hF _ _ _) (by norm_num))
    have hlen:(canonicalRoute (fun i=>(stride:ℤ)*p.1 i)).length=stride*actualOrdinaryEllCoverLength432 p.1:=by
      rw [canonicalRoute_length]
      unfold actualOrdinaryEllCoverLength432
      simp [Int.natAbs_mul,Finset.mul_sum]
    have hw:R.weight x y p≤Real.exp (σ/2*D):=by
      change Real.exp (a*stride*(actualOldOrdinaryOriginalBandOrderedRoute432 p).length)*
        Real.exp (a*(canonicalRoute (fun i=>(stride:ℤ)*p.1 i)).length)≤_
      rw [actualOldOrdinaryOriginalBandOrderedLength432,hlen,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_right hstride hD]
    change ENNReal.ofReal (‖R.coeff x y p c e‖*R.weight x y p)≤_
    apply ENNReal.ofReal_le_ofReal
    calc
      _≤((B/24)*Real.exp (-σ*D)*C*(1+D)^2)*Real.exp (σ/2*D):=
        mul_le_mul hcoef hw (R.weight_nonneg _ _ _) (by positivity)
      _=_:=by
        unfold actualOldOrdinaryBandShell432
        have h:Real.exp (-σ*D)*Real.exp (σ/2*D)=Real.exp (-(σ/2)*D):=by rw [←Real.exp_add];congr 1;ring
        calc
          _=(B/24)*C*((1+D)^2*(Real.exp (-σ*D)*Real.exp (σ/2*D))):=by ring
          _=_:=by rw [h]
  · unfold ActualCountableColorPath.pricedEntry actualOldOrdinaryOriginalGroupedEnd432 actualOldOrdinaryOriginalBandTransportBank432
    dsimp only [Equiv.refl_apply]
    simp [he]

theorem actualOldOrdinaryOriginalGroupedBandMass432(N M:ℕ)[NeZero M](steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod M)×Fin 4)→SU2)(cut:Fin 4→ZMod M)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(stride:ℕ)(a B σ C:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hC:0≤C)(hstride:2*a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (site:ActualOldOrdinaryOriginalNativeSpin432 M→Fin 4→ZMod N)(Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (hOne:∀(x y:ActualOldOrdinaryOriginalNativeSpin432 M)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3),
      let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
      let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
      let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) site Vcolumn readF a
      ‖R.coeff x y p c e‖≤(‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24)*C*(1+(actualOrdinaryEllCoverLength432 p.1:ℝ))^2)
    (x:ActualOldOrdinaryOriginalNativeSpin432 M)(c:Fin 3):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
    let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) site Vcolumn readF a
    let C0:=ENNReal.ofReal (12*B*C)*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    R.positiveRowMass x c≤C0 ∧ R.positiveColumnMass x c≤C0:=by
  let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readC stride a
  let F:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC stride a
  let R:=actualOldOrdinaryOriginalGroupedEnd432 N A F (fun _ _=>Equiv.refl _) site Vcolumn readF a
  let G:=fun p:ActualOldOrdinaryBandPath432=>ENNReal.ofReal ((B/24)*C*actualOldOrdinaryBandShell432 σ p.1)
  have hsum:12*(∑'p:ActualOldOrdinaryBandPath432,G p)=ENNReal.ofReal (12*B*C)*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ):=by
    simp only [G,ENNReal.ofReal_mul (show 0≤B/24*C by positivity)]
    rw [ENNReal.tsum_mul_left,actualOldOrdinaryBandShellTsum432 σ hσ]
    have h:12*ENNReal.ofReal (B/24*C)*24=ENNReal.ofReal (12*B*C):=by
      rw [show (12:ℝ≥0∞)=ENNReal.ofReal (12:ℝ) by norm_num,show (24:ℝ≥0∞)=ENNReal.ofReal (24:ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1;ring
    rw [←h]
    ac_rfl
  constructor
  · rw [←hsum]
    change (∑'y:ActualOldOrdinaryOriginalNativeSpin432 M,∑'e:Fin 3,∑'p:ActualOldOrdinaryBandPath432,R.pricedEntry x y p c e)≤_
    apply actualOldOrdinaryBandEndpointMassRow432 _ (fun p=>actualOldOrdinaryOriginalRouteEnd432 M x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)) G
    intro y p e
    simpa [R,G,A,F,eq_comm] using actualOldOrdinaryOriginalGroupedBandPathMass432 N M steps U cut readC stride a B σ C ha hB hσ hC hstride hF site Vcolumn readF x y p c e (hOne x y p c e)
  · rw [←hsum]
    change (∑'y:ActualOldOrdinaryOriginalNativeSpin432 M,∑'e:Fin 3,∑'p:ActualOldOrdinaryBandPath432,R.pricedEntry y x p e c)≤_
    apply actualOldOrdinaryBandEndpointMassRow432 _ (fun p i=>x.1 i-(p.1 i:ZMod M)) G
    intro y p e
    have h:=actualOldOrdinaryOriginalGroupedBandPathMass432 N M steps U cut readC stride a B σ C ha hB hσ hC hstride hF site Vcolumn readF y x p e c (hOne y x p e c)
    apply h.trans
    split_ifs with h1 h2
    · rfl
    · exfalso;apply h2;funext i
      have hh:=congrFun h1 i
      rw [actualOldOrdinaryOriginalBandOrderedEndpoint432] at hh
      exact eq_sub_of_add_eq hh
    · exact bot_le
    · rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedBandPathMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedBandMass432
