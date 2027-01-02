import ActualOldOrdinaryBareProjectionUniformStrip432
import ActualOldOrdinaryProjectionUniformStrip432
/-! Actual old incoming projection and outgoing projection on one
common strip fixed before all admitted periods and histories;
incoming nonempty has J or J+1, empty is genuine bare source. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex Matrix
set_option maxHeartbeats 1500000
theorem actualOldOrdinaryGramAliasBoxMaps432(L:ℕ)(hL:0<L)(hodd:L%2=1)(l:HistAlias L)
    (w:ℝ)(hw:0<w):Set.MapsTo (fun p=>histAliasMomentum L p l)
      (actualHistoryComplexBox432 w) (actualHistoryComplexBox432 w):=by
  intro p hp i
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL
  have hOff:=actualHistAliasOffsetBound432 L hodd l i
  constructor
  · rw [actualHistAliasRe432,abs_div,abs_of_pos hLr]
    apply (div_lt_iff₀ hLr).2
    calc
      _≤|(p i).re|+|2*Real.pi*actualHistAliasRealOffset432 L l i|:=abs_add_le _ _
      _<Real.pi+w+2*Real.pi*|actualHistAliasRealOffset432 L l i|:=by
        rw [abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
        linarith [(hp i).1]
      _≤_:=(by nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left hOff (show 0≤2*Real.pi by positivity),
        mul_nonneg hw.le (sub_nonneg.mpr hL1)])
  · rw [actualHistAliasImag432 L hL p l i,abs_div,abs_of_pos hLr]
    exact (div_lt_iff₀ hLr).2 ((hp i).2.trans_le (by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hL1)]))

theorem actualOldOrdinaryGramProjectionCommonStrip432(J:ℕ):
  ∃w B:ℝ,0<w ∧ w≤Real.pi/2 ∧ 0<B ∧
    ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀i j:Fin 4,
        (DifferentiableOn ℂ (fun p=>actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j)
          (actualHistoryComplexBox432 w) ∧ ∀p∈actualHistoryComplexBox432 w,‖actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p i j‖≤B) ∧
        (DifferentiableOn ℂ (fun p=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail p i j)
          (actualHistoryComplexBox432 w) ∧ ∀p∈actualHistoryComplexBox432 w,‖actualOldOrdinaryVariableSpinProjectionLiteral432 tail p i j‖≤B):=by
  obtain ⟨w0,B0,hw0,hB0,hbare⟩:=actualOldOrdinaryBareProjectionUniformStrip432
  obtain ⟨w1,B1,hw1,hB1,hP1⟩:=actualOldOrdinaryProjectionUniformStrip432 J
  obtain ⟨w2,B2,hw2,hB2,hP2⟩:=actualOldOrdinaryProjectionUniformStrip432 (J+1)
  let w:=min (Real.pi/2) (min w0 (min w1 w2))
  let B:=B0+B1+B2
  have hw:0<w:=lt_min (by positivity) (lt_min hw0 (lt_min hw1 hw2))
  have hw0':w≤w0:=(min_le_right _ _).trans (min_le_left _ _)
  have hw1':w≤w1:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw2':w≤w2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub(z:ℝ)(hz:w≤z):actualHistoryComplexBox432 w⊆actualHistoryComplexBox432 z:=fun p hp k=>
    ⟨(hp k).1.trans_le (by linarith),(hp k).2.trans_le hz⟩
  refine ⟨w,B,hw,min_le_left _ _,by dsimp [B];positivity,?_⟩
  intro s tail hJ hAd hm hodd i j
  have h1:=hP1 s tail hJ hAd hm hodd i j
  refine ⟨⟨h1.1.mono (hsub w1 hw1'),fun p hp=>(h1.2 p (hsub w1 hw1' hp)).trans (by dsimp [B];linarith)⟩,?_⟩
  cases tail with
  | nil=>
    exact ⟨(hbare i j).1.mono (hsub w0 hw0'),fun p hp=>((hbare i j).2 p (hsub w0 hw0' hp)).trans (by dsimp [B];linarith)⟩
  | cons t ts=>
    obtain ⟨_,_,hJ0,hJu,hJv,hAdt⟩:=hAd
    have hmt:1≤t.J-1:=by omega
    have hot:∀a∈t::ts,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
    rcases (show t.J=J∨t.J=J+1 by omega) with ht|ht
    · have h:=hP1 t ts ht hAdt hmt hot i j
      exact ⟨h.1.mono (hsub w1 hw1'),fun p hp=>(h.2 p (hsub w1 hw1' hp)).trans (by dsimp [B];linarith)⟩
    · have h:=hP2 t ts ht hAdt hmt hot i j
      exact ⟨h.1.mono (hsub w2 hw2'),fun p hp=>(h.2 p (hsub w2 hw2' hp)).trans (by dsimp [B];linarith)⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryGramAliasBoxMaps432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryGramProjectionCommonStrip432
