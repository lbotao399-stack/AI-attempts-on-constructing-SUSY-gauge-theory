import ActualEllContourIntegralDerivative432

/-! Obtain the fixed actual contour entry bound by compactness
inside the actual admitted larger physical box. No uniform
history estimate or root interval substitution. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Interval Matrix.Norms.Elementwise

def actualHistoryClosedComplexBox432 (v:ℝ):Set HistMomentum:=
  {p|∀i,|(p i).re|≤Real.pi+v ∧ |(p i).im|≤v}

theorem actualHistoryClosedComplexBoxCompact432 (v:ℝ):
    IsCompact (actualHistoryClosedComplexBox432 v):=by
  let K:=Set.Icc (fun _:Fin 4=>-(Real.pi+v)) (fun _=>Real.pi+v) ×ˢ
    Set.Icc (fun _:Fin 4=>-v) (fun _=>v)
  let f:(Fin 4→ℝ)×(Fin 4→ℝ)→HistMomentum:=fun q i=>(q.1 i:ℂ)+Complex.I*(q.2 i:ℂ)
  have hf:Continuous f:=by
    apply continuous_pi
    intro i
    fun_prop
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have he:f '' K=actualHistoryClosedComplexBox432 v:=by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩ i
      exact ⟨by simpa [f,Complex.mul_re,Complex.I_re,Complex.I_im] using
        (abs_le.mpr ⟨hq.1.1 i,hq.1.2 i⟩),
        by simpa [f,Complex.mul_im,Complex.I_re,Complex.I_im] using
        (abs_le.mpr ⟨hq.2.1 i,hq.2.2 i⟩)⟩
    · intro hp
      refine ⟨(fun i=>(p i).re,fun i=>(p i).im),?_,?_⟩
      · exact ⟨⟨fun i=>(abs_le.mp (hp i).1).1,fun i=>(abs_le.mp (hp i).1).2⟩,
          ⟨fun i=>(abs_le.mp (hp i).2).1,fun i=>(abs_le.mp (hp i).2).2⟩⟩
      · funext i
        apply Complex.ext <;> simp [f,Complex.mul_re,Complex.mul_im]
  rw [←he]
  exact hK.image hf

theorem actualEllContourFixedEntryBound432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (v w:ℝ)(hv:0<v)(hw:v<w)
    (hBox:∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) p ∧
      ∀t∈Set.Icc (0:ℝ) 1,(actualEllContourMatrix432 steps row p t).det≠0)
    (a b:HistTwo):
    ∃C:ℝ,0≤C∧∀p∈actualHistoryComplexBox432 v,
      ‖actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p a b‖≤C:=by
  let K:=actualHistoryClosedComplexBox432 v ×ˢ Set.Icc (0:ℝ) 1
  let G:HistMomentum×ℝ→ℂ:=fun pt=>actualEllComplexIntegrand432 steps row a b (pt.1,(pt.2:ℂ))
  have hK:IsCompact K:=(actualHistoryClosedComplexBoxCompact432 v).prod isCompact_Icc
  have hsub:actualHistoryClosedComplexBox432 v⊆actualHistoryComplexBox432 w:=by
    intro p hp i
    exact ⟨(hp i).1.trans_lt (by linarith),(hp i).2.trans_lt hw⟩
  have hE:Continuous (fun pt:HistMomentum×ℝ=>(pt.1,(pt.2:ℂ))):=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hG:ContinuousOn G K:=by
    intro pt hp
    have hP:=hBox pt.1 (hsub hp.1)
    have ha : ContinuousAt (actualEllComplexIntegrand432 steps row a b) (pt.1,(pt.2:ℂ)) :=
      (actualEllComplexIntegrandAnalyticAt432 steps row hm hM a b pt.1 pt.2 hP.1 (hP.2 pt.2 hp.2)).continuousAt
    have hb : ContinuousAt (fun pt : HistMomentum×ℝ => (pt.1,(pt.2:ℂ))) pt := hE.continuousAt
    exact (ContinuousAt.comp (f:=fun pt : HistMomentum×ℝ => (pt.1,(pt.2:ℂ))) (g:=actualEllComplexIntegrand432 steps row a b) ha hb).continuousWithinAt
  obtain ⟨B,hB⟩:BddAbove ((fun pt=>‖G pt‖) '' K):=(hK.image_of_continuousOn hG.norm).bddAbove
  let C:=max B 0
  refine ⟨C,le_max_right _ _,?_⟩
  intro p hp
  rw [actualEllSymbolLiteralIntegral432]
  have hpK:p∈actualHistoryClosedComplexBox432 v:=fun i=>⟨(hp i).1.le,(hp i).2.le⟩
  have hnorm:∀t∈Set.uIcc (0:ℝ) 1,‖G (p,t)‖≤C:=by
    intro t ht
    rw [uIcc_of_le (by norm_num: (0:ℝ)≤1)] at ht
    exact (hB ⟨(p,t),⟨hpK,ht⟩,rfl⟩).trans (le_max_left _ _)
  have hnorm':∀t∈Set.uIoc (0:ℝ) 1,‖G (p,t)‖≤C:=
    fun t ht=>hnorm t (Set.uIoc_subset_uIcc ht)
  simpa [G] using intervalIntegral.norm_integral_le_of_norm_le_const hnorm'

/-- Maximize over the true finite six by six exterior rows. -/
theorem actualEllContourFixedBound432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hm:0<row.fineRoot.lower)(hM:row.fineRoot.lower≤row.fineRoot.upper)
    (v w:ℝ)(hv:0<v)(hw:v<w)
    (hBox:∀p∈actualHistoryComplexBox432 w,
      AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) p ∧
      ∀t∈Set.Icc (0:ℝ) 1,(actualEllContourMatrix432 steps row p t).det≠0):
    ∃C:ℝ,0≤C∧∀p∈actualHistoryComplexBox432 v,∀a b:HistTwo,
      ‖actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot p a b‖≤C:=by
  classical
  choose c hc using actualEllContourFixedEntryBound432 steps row hm hM v w hv hw hBox
  let C:=∑ ab:HistTwo×HistTwo,c ab.1 ab.2
  refine ⟨C,Finset.sum_nonneg (fun ab _=>(hc ab.1 ab.2).1),?_⟩
  intro p hp a b
  exact ((hc a b).2 p hp).trans (Finset.single_le_sum (fun ab _=>(hc ab.1 ab.2).1) (Finset.mem_univ (a,b)))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEllContourFixedBound432
