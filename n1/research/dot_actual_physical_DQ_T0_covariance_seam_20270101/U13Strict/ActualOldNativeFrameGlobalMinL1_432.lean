import ActualOldNativeFrameClusterL1_432

/-! Actual original all-real frame global minimizer (10.2).
If average pair chord D≤1/32, true site mean has norm≥1/2.
Each one-site minimizer is normalized row mean when its
own average chord d_i≤1/4. Compare normalized means by
2||row−mean||/||mean||; large rows use compact diameter.
No weak chart or sup pair assumption. Source-only. -/
noncomputable section
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualNativeQuaternionChord851 ActualPredictorTrueMean851
open scoped BigOperators
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualOldNormalizedMeanPairNear432(A B:QSpace)(hA:A≠0)(hB:B≠0):
    ‖qvec (normalizedGroup A hA)-qvec (normalizedGroup B hB)‖≤
      2*‖A-B‖/‖B‖:=by
  let a:=qvec (normalizedGroup A hA)
  let b:=qvec (normalizedGroup B hB)
  have ha:‖a‖=1:=qvecNorm _
  have hb:‖b‖=1:=qvecNorm _
  have hAa:A=‖A‖ • a:=by
    dsimp [a]
    rw [normalizedGroupRead,normalizedVector,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hA),one_smul]
  have hBb:B=‖B‖ • b:=by
    dsimp [b]
    rw [normalizedGroupRead,normalizedVector,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hB),one_smul]
  have hnorm:=abs_norm_sub_norm_le A B
  have hpos:0<‖B‖:=norm_pos_iff.mpr hB
  have he:‖B‖ • (a-b)=(A-B)+(‖B‖-‖A‖) • a:=by
    rw [show A-B=‖A‖ • a-‖B‖ • b from congrArg₂ (·-·) hAa hBb]
    module
  have hh:‖B‖*‖a-b‖≤2*‖A-B‖:=by
    rw [←Real.norm_of_nonneg hpos.le,←norm_smul,he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,ha,mul_one,abs_sub_comm]
    linarith
  exact (le_div_iff₀ hpos).2 (by simpa [mul_comm] using hh)

/-- The genuine row mean determines the selected global
minimum even when the original root is the current row:
global unrooted optimality follows from root normalization
and common-left symmetry separately. -/
theorem actualOldGlobalFrameL1_432
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g):
    ∃c:SU2,∑i:I,chord (c⁻¹*h i)≤
      64*((Fintype.card I:ℝ)⁻¹*actualOldPairChordTotal432 W w):=by
  let p:ℝ:=Fintype.card I
  let D:=actualOldPairChordTotal432 W w/(p^2)
  let d:=actualOldPairChordRow432 W w
  have hp:0<p:=by dsimp [p];exact_mod_cast Fintype.card_pos
  have hsum:∑i:I,d i=p*D:=by
    unfold d D actualOldPairChordRow432 actualOldPairChordTotal432
    rw [←Finset.mul_sum]
    field_simp [hp.ne']
    dsimp [p]
    exact mul_comm _ _
  have hD:0≤D:=by
    unfold D actualOldPairChordTotal432
    exact div_nonneg (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>Finset.sum_nonneg (fun o _=>mul_nonneg (hw o) (Real.sqrt_nonneg _))))) (sq_nonneg _)
  by_cases hsmall:D≤1/32
  · let δ:=Real.sqrt (2*D)
    have hδ:0≤δ:=Real.sqrt_nonneg _
    have hδsq:δ^2=2*D:=Real.sq_sqrt (by positivity)
    have hδcap:δ≤1/4:=by
      apply (sq_le_sq₀ hδ (by norm_num)).1
      rw [hδsq]
      linarith
    have hpair:∑i:I,∑j:I,chord (h i*(h j)⁻¹)^2≤4*p^2*δ^2:=by
      refine (actualOldFramePairL1Bound432 W w hw hs h hmin).trans_eq ?_
      rw [hδsq]
      unfold D
      field_simp [hp.ne']
      <;> ring
    obtain ⟨x0,hroot⟩:=actualClusterRoot h δ hpair
    have hmnear:=actualClusterMean h x0 δ hδ hroot
    have hm:1/2≤‖siteMean h‖:=by
      have hnorm:=norm_sub_norm_le (qvec (h x0)) (siteMean h)
      rw [qvecNorm,norm_sub_rev] at hnorm
      linarith
    have hmn:siteMean h≠0:=by
      intro hh;rw [hh,norm_zero] at hm;linarith
    let c:=normalizedGroup (siteMean h) hmn
    refine ⟨c,?_⟩
    have hpoint:∀i:I,chord (c⁻¹*h i)≤8*d i:=by
      intro i
      by_cases hi:d i≤1/4
      · have hr:=actualOldFrameRowMeanL1Near432 W w hw hs h i
        have hnon:rowMean W w h i≠0:=by
          intro hh
          rw [hh,zero_sub,norm_neg] at hr
          linarith
        let R:=rowTarget W h i
        let ω:=rowWeight (I:=I) w
        let A:=actualAvg R ω
        let q:=normalizedGroup A hnon
        have hrow:=actualGlobalMinRow W w rev hWrev hwrev hself hw h hmin i q
        have hobj:actualObjective R ω (h i)≤actualObjective R ω q:=by
          dsimp [R,ω]
          rw [rowObjectiveRead,rowObjectiveRead]
          exact mul_le_mul_of_nonneg_left hrow (by positivity)
        have hu:=actualUniqueMean R ω (rowWeightSum w hs) hnon (h i)
        have he:h i=q:=hu.2 (le_antisymm hobj hu.1)
        have hc:chord (c⁻¹*h i)=‖qvec (h i)-qvec c‖:=by
          rw [relativeChordEuclidean]
          have heq:c⁻¹*h i=c⁻¹*(h i*c⁻¹)*(c⁻¹)⁻¹:=by group
          rw [heq,XuGap.ActualRepairPathCompatibility851.chordConj]
        rw [hc,he]
        have hnorm:=actualOldNormalizedMeanPairNear432 A (siteMean h) hnon hmn
        refine hnorm.trans ?_
        change ‖A-siteMean h‖≤d i at hr
        have hr':0≤d i:=(norm_nonneg _).trans hr
        apply (div_le_iff₀ (norm_pos_iff.mpr hmn)).2
        have hm0:=mul_le_mul_of_nonneg_left hm (show 0≤8*d i by positivity)
        nlinarith [hr]
      · exact (Step17Source.Occupied.Marked.actualOldNativeCompactChordLeTwo432 _).trans (by linarith [not_le.mp hi])
    calc
      _≤∑i:I,8*d i:=Finset.sum_le_sum (fun i _=>hpoint i)
      _=8*p*D:=by rw [←Finset.mul_sum,hsum]; ring
      _≤64*(p⁻¹*actualOldPairChordTotal432 W w):=by
        have hh:p*D=p⁻¹*actualOldPairChordTotal432 W w:=by unfold D;field_simp [hp.ne']
        rw [←hh]
        nlinarith [mul_nonneg hp.le hD]
  · refine ⟨1,?_⟩
    calc
      _≤∑_i:I,(2:ℝ):=Finset.sum_le_sum (fun i _=>Step17Source.Occupied.Marked.actualOldNativeCompactChordLeTwo432 _)
      _=2*p:=by simp [p,Finset.sum_const,nsmul_eq_mul,mul_comm]
      _≤64*(p⁻¹*actualOldPairChordTotal432 W w):=by
        have hh:p*D=p⁻¹*actualOldPairChordTotal432 W w:=by unfold D;field_simp [hp.ne']
        rw [←hh]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hsmall)) hp.le]

end XuGap.ActualFrameRowMinimizer851

#print axioms XuGap.ActualFrameRowMinimizer851.actualOldGlobalFrameL1_432
