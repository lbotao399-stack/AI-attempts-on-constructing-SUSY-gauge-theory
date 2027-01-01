import B7ActualOldOriginalAPPolynomialSeamRank432

/-! Actual same-link common-support A/P overlap seam perturbation is a
surface-rank polynomial piece plus a volume-uniform small operator-norm
remainder. This is finite original physical spectral input, not yet
normalized vacuum comparison. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdmittedPolarityU01 LatticeGap
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_AP_polarity_lowRank_plus_small (U:Config n)(β:ℝ)(R:ℕ)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0):
    ∃ L E:Op n,polarity (wilsonH U)-polarity (Magnetic.wilsonH U)=L+E ∧
      L.rank≤192*R*n^3 ∧ ‖E‖≤1024*qBound^R:=by
  let A:=wilsonH U
  let B:=Magnetic.wilsonH U
  let L:=partialPolarity A R-partialPolarity B R
  let E:=(polarity A-partialPolarity A R)-(polarity B-partialPolarity B R)
  refine ⟨L,E,?_,actual_AP_partialPolarity_rank U R,?_⟩
  · dsimp [L,E,A,B]
    abel
  · have hA':‖slack A‖≤qBound:=actual_slack_admitted β U hA
    have hB':‖slack B‖≤qBound:=LatticeDag.Periodic.slack_bound hP
    have ha:=original_polarity_tail A R hA'
    have hb:=original_polarity_tail B R hB'
    have hA8:‖A‖≤8:=actual_A_norm_le_eight U β hA
    have hB8:‖B‖≤8:=actual_P_norm_le_eight U β hP
    have hc: (‖A‖+‖B‖)/16≤1:=by linarith
    let T:=qBound^R*(1-qBound)⁻¹
    have hT:0≤T:=mul_nonneg (pow_nonneg (by norm_num [qBound]) _) (inv_nonneg.mpr (by norm_num [qBound]))
    calc
      _≤‖polarity A-partialPolarity A R‖+‖polarity B-partialPolarity B R‖:=norm_sub_le _ _
      _≤(‖A‖/16)*T+(‖B‖/16)*T:=add_le_add ha hb
      _=((‖A‖+‖B‖)/16)*T:=by ring
      _≤1*T:=mul_le_mul_of_nonneg_right hc hT
      _=_:=by dsimp [T];norm_num [qBound];ring

theorem actual_AP_partialPolarity_rank_fraction (U:Config n)(R:ℕ):
    (((partialPolarity (wilsonH U) R-partialPolarity (Magnetic.wilsonH U) R).rank:ℕ):ℝ)/
    (slotCount n:ℝ)≤16*(R:ℝ)/(n:ℝ):=by
  have hr:(((partialPolarity (wilsonH U) R-partialPolarity (Magnetic.wilsonH U) R).rank:ℕ):ℝ)≤
      192*(R:ℝ)*(n:ℝ)^3:=by exact_mod_cast actual_AP_partialPolarity_rank U R
  have hn:0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs:(slotCount n:ℝ)=12*(n:ℝ)^4:=by unfold slotCount;push_cast;ring
  rw [hs]
  refine (div_le_div_of_nonneg_right hr (by positivity)).trans ?_
  exact le_of_eq (by field_simp [ne_of_gt hn];ring)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_polarity_lowRank_plus_small
#print axioms B7ActualOldOriginalObsGauge.actual_AP_partialPolarity_rank_fraction
