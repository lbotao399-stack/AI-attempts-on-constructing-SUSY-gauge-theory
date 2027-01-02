import ActualOldOrdinaryOriginalContourCorrectorUniformPrice432
import ActualOldOrdinaryCountablePositiveLinear432
/-! Reentry of the actual original real complete corrector price into
same full native ENNReal path mass (all three intermediate colors). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1600000

theorem actualOldOrdinaryOriginalCorrectorPositiveMass432(J:ℕ):
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(N V:ℕ)[NeZero N][NeZero V],N=s.L*V→
      ∀(Read:Type)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
        (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ),0≤a→a≤η/(2*(s.L:ℝ)^3)→
      ∀(t:ℝ)(x:ActualOldOrdinaryPhysicalCompression432 N V)(c:Fin 3),
      let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
      let lo:=((C*(s.L:ℝ))⁻¹)^2
      let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
      let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N V s tail ζ U cut readF a
      A.positiveRowMass x c≤ENNReal.ofReal (K*(s.L:ℝ)^14) ∧
      A.positiveColumnMass x c≤ENNReal.ofReal (K*(s.L:ℝ)^14):=by
  obtain ⟨η,M,K,hη,hM,hK,hA⟩:=actualOldOrdinaryOriginalContourCorrectorUniformPrice432 J
  refine ⟨η,M,3*K,hη,hM,by positivity,?_⟩
  intro s tail hJ hAd hm ho N V _ _ hNV Read U cut readF a ha haL t x c
  let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
  let lo:=((C*(s.L:ℝ))⁻¹)^2
  let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
  let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N V s tail ζ U cut readF a
  let I:=ActualOldOrdinaryPhysicalCompression432 N V
  let B:=K*(s.L:ℝ)^14
  have hmassR(e:Fin 3):
      (∑'d:LiftVector,∑'j:I,A.pricedEntry x j d c e)≤ENNReal.ofReal B:=by
    obtain ⟨⟨hs,hb⟩,_⟩:=hA s tail hJ hAd hm ho N V hNV Read U cut readF a ha haL t x c e
    have h0(d:LiftVector):0≤∑j:I,‖A.coeff x j d c e‖*A.weight x j d:=Finset.sum_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))
    simp only [tsum_fintype,ActualCountableColorPath.pricedEntry,←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))]
    rw [←ENNReal.ofReal_tsum_of_nonneg h0 hs]
    exact ENNReal.ofReal_le_ofReal hb
  have hmassC(e:Fin 3):
      (∑'d:LiftVector,∑'i:I,A.pricedEntry i x d e c)≤ENNReal.ofReal B:=by
    obtain ⟨_,hs,hb⟩:=hA s tail hJ hAd hm ho N V hNV Read U cut readF a ha haL t x e c
    have h0(d:LiftVector):0≤∑i:I,‖A.coeff i x d e c‖*A.weight i x d:=Finset.sum_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))
    simp only [tsum_fintype,ActualCountableColorPath.pricedEntry,←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (A.weight_nonneg _ _ _))]
    rw [←ENNReal.ofReal_tsum_of_nonneg h0 hs]
    exact ENNReal.ofReal_le_ofReal hb
  have hsum:(∑'e:Fin 3,ENNReal.ofReal B)=ENNReal.ofReal (3*K*(s.L:ℝ)^14):=by
    simp only [tsum_fintype,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
    rw [show ((Finset.univ:Finset (Fin 3)).card)=3 by simp];norm_num only [Nat.cast_ofNat]
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [B]
    ring
  constructor
  · change (∑'j:I,∑'e:Fin 3,∑'d:LiftVector,A.pricedEntry x j d c e)≤_
    calc
      _=∑'e:Fin 3,∑'d:LiftVector,∑'j:I,A.pricedEntry x j d c e:=by
        rw [ENNReal.tsum_comm]
        apply tsum_congr;intro e;rw [ENNReal.tsum_comm]
      _≤∑'e:Fin 3,ENNReal.ofReal B:=ENNReal.tsum_le_tsum hmassR
      _=_:=hsum
  · change (∑'i:I,∑'e:Fin 3,∑'d:LiftVector,A.pricedEntry i x d e c)≤_
    calc
      _=∑'e:Fin 3,∑'d:LiftVector,∑'i:I,A.pricedEntry i x d e c:=by
        rw [ENNReal.tsum_comm]
        apply tsum_congr;intro e;rw [ENNReal.tsum_comm]
      _≤∑'e:Fin 3,ENNReal.ofReal B:=ENNReal.tsum_le_tsum hmassC
      _=_:=hsum
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorPositiveMass432
