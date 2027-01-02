import ActualOldOrdinaryGramAliasAllRealFloor432
import ActualOldOrdinaryGramContourInverse432
import ActualOldOrdinaryGramStripClamp432
/-! True actual alias Gram contour inverse, with width c(J)/L²
and norm O_J(L²). Real lower is the actual quantitative normal
solve, upper and variation are actual same Fourier alias Gram.
No complex inverse callback; no uniform p=0 graph division. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 1800000
theorem actualOldOrdinaryGramAliasContourUniform432(J:ℕ):
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(t:ℝ)(p:HistMomentum),p∈actualHistoryComplexBox432 (η/(s.L:ℝ)^2)→
      let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
      let lo:=((C*(s.L:ℝ))⁻¹)^2
      let Z:=actualOldOrdinaryHistoryGramAlias432 s tail p-
        actualOldOrdinaryGramContourPoint432 lo M t•1
      IsUnit Z ∧ ‖Z⁻¹‖≤K*(s.L:ℝ)^2:=by
  obtain ⟨w,M,hw,hwπ,hM,hA⟩:=actualOldOrdinaryGramAliasStripUpper432 J
  let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 J
  have hC:0<C:=by
    unfold C actualOldOrdinaryHistoryGramQuantitativeConstant432 actualOldOrdinaryGramSolveConst432
      actualOldOrdinaryGramSolveAConst432 actualOldOrdinaryGramSolveBConst432 actualOldOrdinaryGramSolveRConst432
    have hC0:0≤actualOldOrdinaryGramPrimitiveConstant432 J:=by
      unfold actualOldOrdinaryGramPrimitiveConstant432 actualHistAliasLineConstant432
      have h:=actualOldOrdinaryNonprincipalGraphConstantNonneg432 J 0
      have hc:=actualOldNativePrincipalBoxLowerPositive432 0
      positivity
    positivity
  let η:=min (w/4) (w/(16*M*C^2))
  let K:=4*C^2
  have hη:0<η:=lt_min (by positivity) (by positivity)
  refine ⟨η,M,K,hη,hM,by unfold K;positivity,?_⟩
  intro s tail hJ hAd hm hodd t p hp
  let L:ℝ:=s.L
  let a:=η/L^2
  let lo:=((C*L)⁻¹)^2
  let A:=actualOldOrdinaryHistoryGramAlias432 s tail
  have hL:0<L:=by change 0<(s.L:ℝ);exact_mod_cast s.hL
  have hL1:1≤L:=by change 1≤(s.L:ℝ);exact_mod_cast (show 1≤s.L by have h:=s.hL;omega)
  have hL2:1≤L^2:=by nlinarith
  have ha:0<a:=by unfold a;positivity
  have haη:a≤η:=div_le_self hη.le hL2
  have haW:2*a<w:=by have h:η≤w/4:=min_le_left _ _;linarith
  have hlo:0<lo:=by unfold lo;positivity
  obtain ⟨hAn,hUpper⟩:=hA s tail hJ hAd hm hodd
  obtain ⟨x,hx,hpx⟩:=actualOldOrdinaryGramStripClamp432 a ha p hp
  have hpw:‖p-actualHistoryRealEmbed432 x‖<w:=hpx.trans_lt haW
  have hcbox:actualHistoryRealEmbed432 x∈actualHistoryComplexBox432 w:=
    actualOldOrdinaryBandStripBall432 w hw x hx (Metric.mem_ball_self hw)
  have hUpperR:=hUpper _ hcbox
  have hDiff:=actualOldOrdinaryGramOperatorSchwarz432 A w M hw hM.le hAn hUpper x hx p hpw
  have hDif:‖A p-A (actualHistoryRealEmbed432 x)‖≤lo/4:=by
    calc
      _≤(2*M/w)*‖p-actualHistoryRealEmbed432 x‖:=hDiff
      _≤(2*M/w)*(2*a):=mul_le_mul_of_nonneg_left hpx (by positivity)
      _≤lo/4:=by
        have hη':η≤w/(16*M*C^2):=min_le_right _ _
        have he: (2*M/w)*(2*a)=4*M*η/(w*L^2):=by dsimp [a];ring
        have he':lo/4=(1:ℝ)/(4*C^2*L^2):=by dsimp [lo];field_simp [hC.ne',hL.ne'] <;> ring
        rw [he,he']
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have h:η*(16*M*C^2)≤w:=(le_div_iff₀ (by positivity)).1 hη'
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg L)]
  obtain ⟨_,hlo',hHerm,hfloor⟩:=actualOldOrdinaryGramAliasAllRealFloor432 s tail hAd hm hodd w hw hAn x hx
  have hfloor':∀v:ActualOldOrdinaryCompression432 s.L→ℂ,lo*actualOldOrdinaryGramL2Vec432 v^2≤
      (dotProduct (star v) (A (actualHistoryRealEmbed432 x)*ᵥ v)).re:=by
    have hh:lo=((actualOldOrdinaryHistoryGramQuantitativeConstant432 s.J*(s.L:ℝ))⁻¹)^2:=by simp only [lo,C,L,hJ]
    rw [hh]
    exact hfloor
  obtain ⟨hU,hInv⟩:=actualOldOrdinaryGramContourPerturbInverse432 (A (actualHistoryRealEmbed432 x)) (A p)
    hHerm lo M t hlo hfloor' hUpperR hDif
  refine ⟨hU,hInv.trans_eq ?_⟩
  dsimp [lo,K]
  field_simp [hC.ne',hL.ne'] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasContourUniform432
