import ActualOldOrdinaryOriginalContourCorrectorUniformPrice432
import ActualOldOrdinaryContourPathMoment432
/-! Same literal actual contour corrector path length moment q
with extra L^(3q), paid by spare original exponential weight.
No extra index or arbitrary marked support callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1700000
theorem actualOldOrdinaryOriginalContourCorrectorUniformMoment432(J q:ℕ):
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(N V:ℕ)[NeZero N][NeZero V],N=s.L*V→
      ∀(Read:Type)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
        (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ),0≤a→a≤η/(4*(s.L:ℝ)^3)→
      ∀(t:ℝ)(x:ActualOldOrdinaryPhysicalCompression432 N V)(c e:Fin 3),
      let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
      let lo:=((C*(s.L:ℝ))⁻¹)^2
      let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
      let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N V s tail ζ U cut readF a
      let f:=fun i j d=>‖A.coeff i j d c e‖*A.weight i j d*((canonicalRoute (A.lift i j d)).length:ℝ)^q
      (Summable (fun d:LiftVector=>∑j:ActualOldOrdinaryPhysicalCompression432 N V,f x j d) ∧
        (∑'d:LiftVector,∑j:ActualOldOrdinaryPhysicalCompression432 N V,f x j d)≤K*(s.L:ℝ)^(14+3*q)) ∧
      (Summable (fun d:LiftVector=>∑i:ActualOldOrdinaryPhysicalCompression432 N V,f i x d) ∧
        (∑'d:LiftVector,∑i:ActualOldOrdinaryPhysicalCompression432 N V,f i x d)≤K*(s.L:ℝ)^(14+3*q)):=by
  obtain ⟨η,M,K,hη,hM,hK,hPrice⟩:=actualOldOrdinaryOriginalContourCorrectorUniformPrice432 J
  let Q:ℝ:=(4*(q+1:ℝ)/η)^q
  have hQ:0<Q:=by unfold Q; positivity
  refine ⟨η,M,Q*K,hη,hM,by positivity,?_⟩
  intro s tail hJ hAd hm hodd N V _ _ hNM Read U cut readF a ha haL t x c e
  let L:ℝ:=s.L
  let a':ℝ:=a+η/(4*L^3)
  let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
  let lo:=((C*L)⁻¹)^2
  let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
  let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N V s tail ζ U cut readF a
  let A':=actualOldOrdinaryOriginalContourCorrectorBank432 N V s tail ζ U cut readF a'
  let D:=Q*L^(3*q)
  let I:=ActualOldOrdinaryPhysicalCompression432 N V
  let f:=fun (i j:I) (d:LiftVector)=>‖A.coeff i j d c e‖*A.weight i j d*((canonicalRoute (A.lift i j d)).length:ℝ)^q
  let g:=fun (i j:I) (d:LiftVector)=>‖A'.coeff i j d c e‖*A'.weight i j d
  have hL:1≤L:=by change 1≤(s.L:ℝ);exact_mod_cast (show 1≤s.L by have h:=s.hL;omega)
  have hL0:0<L:=by linarith
  have ha'0:0≤a':=by unfold a';positivity
  have ha':a'≤η/(2*L^3):=by
    change a≤η/(4*L^3) at haL
    unfold a'
    have he:η/(2*L^3)=2*(η/(4*L^3)):=by ring
    rw [he]
    linarith
  have hD:0≤D:=by unfold D;positivity
  obtain ⟨⟨hR,hRp⟩,hC,hCp⟩:=hPrice s tail hJ hAd hm hodd N V hNM Read U cut readF a' ha'0 ha' t x c e
  have hf0(i j:I)(d:LiftVector):0≤f i j d:=mul_nonneg (mul_nonneg (norm_nonneg _) (A.weight_nonneg i j d)) (by positivity)
  have hpoint(i j:I)(d:LiftVector):f i j d≤D*g i j d:=by
    let n:ℕ:=(canonicalRoute (actualOldOrdinaryOriginalContourLift432 N V s.L s.hL i j d)).length
    have hw:A.weight i j d=Real.exp (a*n):=rfl
    have hw':A'.weight i j d=Real.exp (a'*n):=rfl
    have hc:A.coeff i j d=A'.coeff i j d:=rfl
    have hn:(canonicalRoute (A.lift i j d)).length=n:=rfl
    have hh:=actualOldOrdinaryContourPathMoment432 η L a hη hL ha n q
    unfold f g
    rw [hc,hw,hw',hn]
    calc
      _=‖A'.coeff i j d c e‖*((n:ℝ)^q*Real.exp (a*n)):=by ring
      _≤‖A'.coeff i j d c e‖*(D*Real.exp (a'*n)):=mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _=_:=by ring
  have hCost:D*(K*L^14)=Q*K*L^(14+3*q):=by dsimp [D];rw [pow_add];ring
  constructor
  · change Summable (fun d=>∑j:I,f x j d) ∧ (∑'d,∑j:I,f x j d)≤_
    have hb(d:LiftVector):(∑j:I,f x j d)≤D*∑j:I,g x j d:=by
      rw [Finset.mul_sum];exact Finset.sum_le_sum fun j _=>hpoint x j d
    have hs:=hR.mul_left D
    have ht:=Summable.of_nonneg_of_le (fun d=>Finset.sum_nonneg fun j _=>hf0 x j d) hb hs
    refine ⟨ht,(ht.tsum_le_tsum hb hs).trans ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hRp hD).trans_eq hCost
  · change Summable (fun d=>∑i:I,f i x d) ∧ (∑'d,∑i:I,f i x d)≤_
    have hb(d:LiftVector):(∑i:I,f i x d)≤D*∑i:I,g i x d:=by
      rw [Finset.mul_sum];exact Finset.sum_le_sum fun i _=>hpoint i x d
    have hs:=hC.mul_left D
    have ht:=Summable.of_nonneg_of_le (fun d=>Finset.sum_nonneg fun i _=>hf0 i x d) hb hs
    refine ⟨ht,(ht.tsum_le_tsum hb hs).trans ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hCp hD).trans_eq hCost
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalContourCorrectorUniformMoment432
