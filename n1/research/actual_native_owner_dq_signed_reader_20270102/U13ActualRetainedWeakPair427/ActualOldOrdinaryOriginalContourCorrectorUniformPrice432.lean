import ActualOldOrdinaryOriginalContourCorrectorCount432
import ActualOldOrdinaryContourScaledScalarPrice432
/-! Same original physical contour corrector, literal complete weighted
row and column O_J(L¹⁴), with actual strip Fourier amplitude L²
and actual cell count, no independent scalar or budget callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1600000
theorem actualOldOrdinaryOriginalContourCorrectorUniformPrice432(J:ℕ):
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(N V:ℕ)[NeZero N][NeZero V],N=s.L*V→
      ∀(Read:Type)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
        (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ),0≤a→a≤η/(2*(s.L:ℝ)^3)→
      ∀(t:ℝ)(x:ActualOldOrdinaryPhysicalCompression432 N V)(c e:Fin 3),
      let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
      let lo:=((C*(s.L:ℝ))⁻¹)^2
      let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
      let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N V s tail ζ U cut readF a
      (Summable (fun d:LiftVector=>∑j:ActualOldOrdinaryPhysicalCompression432 N V,‖A.coeff x j d c e‖*A.weight x j d) ∧
        (∑'d:LiftVector,∑j:ActualOldOrdinaryPhysicalCompression432 N V,‖A.coeff x j d c e‖*A.weight x j d)≤K*(s.L:ℝ)^14) ∧
      (Summable (fun d:LiftVector=>∑i:ActualOldOrdinaryPhysicalCompression432 N V,‖A.coeff i x d c e‖*A.weight i x d) ∧
        (∑'d:LiftVector,∑i:ActualOldOrdinaryPhysicalCompression432 N V,‖A.coeff i x d c e‖*A.weight i x d)≤K*(s.L:ℝ)^14):=by
  obtain ⟨η,M,K,hη,hM,hK,hF⟩:=actualOldOrdinaryGramPhysicalContourFourier432 J
  let B:=actualOldOrdinaryContourScalarC432 η K
  have hB:0<B:=by unfold B actualOldOrdinaryContourScalarC432;positivity
  refine ⟨η,M,8*B,hη,hM,by positivity,?_⟩
  intro s tail hJ hAd hm hodd N V _ _ hNM Read U cut readF a ha haL t x c e
  let L:ℝ:=s.L
  let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
  let lo:=((C*L)⁻¹)^2
  let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
  let F:=actualOldOrdinaryContourScalarF432 η K L
  have hL:1≤L:=by change 1≤(s.L:ℝ);exact_mod_cast (show 1≤s.L by have h:=s.hL;omega)
  have hF0(d:LiftVector):0≤F d:=by unfold F actualOldOrdinaryContourScalarF432;positivity
  have hA(i j:ActualOldOrdinaryCompression432 s.L)(d:LiftVector):
      ‖actualOldOrdinaryHistoryContourFourier432 s tail ζ i j d‖≤F d:=hF s tail hJ hAd hm hodd t i j d
  obtain ⟨hS,hSum⟩:=actualOldOrdinaryContourScaledScalarPrice432 η K L a hη hK.le hL ha haL
  obtain ⟨⟨hRow,hR⟩,hCol,hC⟩:=actualOldOrdinaryOriginalCorrectorCompletePrice432 N V s tail hNM ζ U cut readF a ha F hF0 hA (B*L^10) hS hSum x c e
  have hL4:1≤L^4:=one_le_pow₀ hL
  have hcost:(4*L^4+4)*(B*L^10)≤8*B*L^14:=by
    calc
      _≤(8*L^4)*(B*L^10):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=_:=by ring
  exact ⟨⟨hRow,hR.trans hcost⟩,hCol,hC.trans hcost⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourCorrectorUniformPrice432
