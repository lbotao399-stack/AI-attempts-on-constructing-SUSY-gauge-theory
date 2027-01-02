import ActualOldNativeDirectSmoothCorrectorFieldWeight432
import ActualOldNativeSmoothCorrectorFlatScalarTsumPrice432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeSmoothCommonJetBudget432(L:ℕ)(hL:0<L)(hn:n=L*m)
 (cut:NativeSite n)(rm:Link n→List Read)(a K:ℝ)(ha:0≤a)(hK:0≤K):
 let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
 let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
 let BR:=Real.exp (a*(16*L))*Real.sqrt L/(L:ℝ)^3
 let BC:=Real.exp (a*(16*L))*(L:ℝ)*Real.sqrt L
 let B:=ENNReal.ofReal (BR+BC)
 let D:=ENNReal.ofReal (K*(1+16*(L:ℝ))^2)
 ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) (3*B)∧
 ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) (3*(D*B))∧
 ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e2) (3*(D*B)):=by
  let A:=actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cut rm a
  let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
  let BR:=Real.exp (a*(16*L))*Real.sqrt L/(L:ℝ)^3
  let BC:=Real.exp (a*(16*L))*(L:ℝ)*Real.sqrt L
  let B:=ENNReal.ofReal (BR+BC)
  let D:=ENNReal.ofReal (K*(1+16*(L:ℝ))^2)
  have hBR:0≤BR:=by dsimp [BR];positivity
  have hBC:0≤BC:=by dsimp [BC];positivity
  have hR:∀i:ActualOldNativeSpinSite432 n,
    (∑'j:ActualOldNativeSpinSite432 m,∑'p:ActualOldNativeSmoothPathChoice432 L,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p 0 0‖))≤B:=
    fun i=>((actualOldNativeSmoothFlatScalarTsumPrice432 L hL hn cut rm a ha).1 i).trans (ENNReal.ofReal_le_ofReal (by exact le_add_of_nonneg_right hBC))
  have hC:∀j:ActualOldNativeSpinSite432 m,
    (∑'i:ActualOldNativeSpinSite432 n,∑'p:ActualOldNativeSmoothPathChoice432 L,ENNReal.ofReal (A.weight i j p*‖A.coeff i j p 0 0‖))≤B:=
    fun j=>((actualOldNativeSmoothFlatScalarTsumPrice432 L hL hn cut rm a ha).2 j).trans (ENNReal.ofReal_le_ofReal (by exact le_add_of_nonneg_left hBR))
  have h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) (3*B):=by
    constructor
    · rintro ⟨i,c⟩
      change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>‖A.coeff i j p 0 0‖)) (i,c)≤_
      rw [actualNativeFlatScalarWordEnvelopeRow432 A _ (fun _ _ _=>norm_nonneg _) i c]
      exact mul_le_mul_left' (hR i) _
    · rintro ⟨j,d⟩
      change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>‖A.coeff i j p 0 0‖)) (j,d)≤_
      rw [actualNativeFlatScalarWordEnvelopeCol432 A _ (fun _ _ _=>norm_nonneg _) j d]
      exact mul_le_mul_left' (hC j) _
  have h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) (3*(D*B)):=by
    constructor
    · rintro ⟨i,c⟩
      change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>P.e1 i j p 0 0)) (i,c)≤_
      rw [actualNativeFlatScalarWordEnvelopeRow432 A _ (fun i j p=>P.pos1 i j p 0 0) i c]
      apply mul_le_mul_left' _ _
      refine (actualNativeWeightedWordTsumScalarBound432
        (fun j p=>A.weight i j p*P.e1 i j p 0 0)
        (fun j p=>A.weight i j p*‖A.coeff i j p 0 0‖)
        (K*(1+16*(L:ℝ))^2) (by positivity)
        (fun j p=>mul_nonneg (A.weight_nonneg i j p) (P.pos1 i j p 0 0))
        (fun j p=>mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _))
        (fun j p=>actualOldNativeSmoothFlatJetWeightBound432 L hL hn cut rm a K hK i j p)).trans ?_
      exact mul_le_mul_left' (hR i) _
    · rintro ⟨j,d⟩
      change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>P.e1 i j p 0 0)) (j,d)≤_
      rw [actualNativeFlatScalarWordEnvelopeCol432 A _ (fun i j p=>P.pos1 i j p 0 0) j d]
      apply mul_le_mul_left' _ _
      refine (actualNativeWeightedWordTsumScalarBound432
        (fun i p=>A.weight i j p*P.e1 i j p 0 0)
        (fun i p=>A.weight i j p*‖A.coeff i j p 0 0‖)
        (K*(1+16*(L:ℝ))^2) (by positivity)
        (fun i p=>mul_nonneg (A.weight_nonneg i j p) (P.pos1 i j p 0 0))
        (fun i p=>mul_nonneg (A.weight_nonneg i j p) (norm_nonneg _))
        (fun i p=>actualOldNativeSmoothFlatJetWeightBound432 L hL hn cut rm a K hK i j p)).trans ?_
      exact mul_le_mul_left' (hC j) _
  exact ⟨h0,h1,h1⟩

theorem actualOldNativeFirstW1CorrectorCommonJetBudget432:
    ∃η C:ℝ,0<η∧0<C∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
    ∀(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)(Read:Type)(cut:NativeSite n)(rm:Link n→List Read)(a K:ℝ),
    0≤a→∀hK:0≤K,a≤η/(4*(L:ℝ)^3)→
    let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0 (fun _=>1) cut rm a
    let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    let B:=ENNReal.ofReal (C*(L:ℝ)^14)
    let s:=η/(4*(L:ℝ)^3)
    let D:=ENNReal.ofReal (K*(2*Real.exp s/s^2))
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) (3*B)∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) (3*(D*B))∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e2) (3*(D*B)):=by
  obtain ⟨η,C,hη,hC,hAll⟩:=actualOldNativeFirstW1CorrectorFlatScalarTsumPrice432
  refine ⟨η,C,hη,hC,?_⟩
  intro L hL ho h3 n m hnz hmz hn Read cut rm a K ha hK haL
  let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0 (fun _=>1) cut rm a
  let s:=η/(4*(L:ℝ)^3)
  let A':=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0 (fun _=>1) cut rm (a+s)
  let P:=actualNativeFlatScalarWordJetEnvelope432 A K hK (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
  let B:=ENNReal.ofReal (C*(L:ℝ)^14)
  let D:=ENNReal.ofReal (K*(2*Real.exp s/s^2))
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hs:0<s:=by dsimp [s];positivity
  have ha':0≤a+s:=by positivity
  have ha'L:a+s≤η/(2*(L:ℝ)^3):=by
    calc
      _≤s+s:=by change a≤s at haL;linarith
      _=_:=by dsimp [s];field_simp <;> norm_num
  have haL':a≤η/(2*(L:ℝ)^3):=le_trans (le_add_of_nonneg_right hs.le) ha'L
  have h0':=hAll L hL ho h3 n m hn Read cut rm a ha haL'
  have h':=hAll L hL ho h3 n m hn Read cut rm (a+s) ha' ha'L
  have h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) (3*B):=by
    constructor
    · rintro ⟨i,c⟩
      change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>‖A.coeff i j p 0 0‖)) (i,c)≤_
      rw [actualNativeFlatScalarWordEnvelopeRow432 A _ (fun _ _ _=>norm_nonneg _) i c]
      exact mul_le_mul_left' (h0'.1 i) _
    · rintro ⟨j,d⟩
      change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>‖A.coeff i j p 0 0‖)) (j,d)≤_
      rw [actualNativeFlatScalarWordEnvelopeCol432 A _ (fun _ _ _=>norm_nonneg _) j d]
      exact mul_le_mul_left' (h0'.2 j) _
  have h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) (3*(D*B)):=by
    constructor
    · rintro ⟨i,c⟩
      change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>P.e1 i j p 0 0)) (i,c)≤_
      rw [actualNativeFlatScalarWordEnvelopeRow432 A _ (fun i j p=>P.pos1 i j p 0 0) i c]
      apply mul_le_mul_left' _ _
      refine (actualNativeWeightedWordTsumScalarBound432
        (fun j p=>A.weight i j p*P.e1 i j p 0 0)
        (fun j p=>A'.weight i j p*‖A'.coeff i j p 0 0‖)
        (K*(2*Real.exp s/s^2)) (by positivity)
        (fun j p=>mul_nonneg (A.weight_nonneg i j p) (P.pos1 i j p 0 0))
        (fun j p=>mul_nonneg (A'.weight_nonneg i j p) (norm_nonneg _))
        (fun j p=>actualOldNativeCorrectorFlatJetWeightReserve432 1 L (by decide) hL hn 0 cut rm a s K hs hK i j p)).trans ?_
      exact mul_le_mul_left' (h'.1 i) _
    · rintro ⟨j,d⟩
      change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A (fun i j p _ _=>P.e1 i j p 0 0)) (j,d)≤_
      rw [actualNativeFlatScalarWordEnvelopeCol432 A _ (fun i j p=>P.pos1 i j p 0 0) j d]
      apply mul_le_mul_left' _ _
      refine (actualNativeWeightedWordTsumScalarBound432
        (fun i p=>A.weight i j p*P.e1 i j p 0 0)
        (fun i p=>A'.weight i j p*‖A'.coeff i j p 0 0‖)
        (K*(2*Real.exp s/s^2)) (by positivity)
        (fun i p=>mul_nonneg (A.weight_nonneg i j p) (P.pos1 i j p 0 0))
        (fun i p=>mul_nonneg (A'.weight_nonneg i j p) (norm_nonneg _))
        (fun i p=>actualOldNativeCorrectorFlatJetWeightReserve432 1 L (by decide) hL hn 0 cut rm a s K hs hK i j p)).trans ?_
      exact mul_le_mul_left' (h'.2 j) _
  exact ⟨h0,h1,h1⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothCommonJetBudget432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1CorrectorCommonJetBudget432
