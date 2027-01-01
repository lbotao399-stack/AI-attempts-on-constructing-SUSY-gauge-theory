import B7ActualOldOriginalAPLocalPolynomial432

/-! Exact actual overlap polarity geometric locality at a fixed literal
physical configuration admitted by both original A and P gauge densities.
No new source-law comparison or normalized integral estimate. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def qBound:ℝ:=1023/1024

def partialPolarity (H:Op n)(R:ℕ):Op n:=
  ((1/16:ℂ) • H)*(∑ k∈Finset.range R,(signCoeff k:ℂ) • (slack H)^k)

theorem entry_norm_le_l2 (A:Op n)(i j:Slot n):‖A i j‖≤‖A‖:=by
  let v:EuclideanSpace ℂ (Slot n):=EuclideanSpace.single j 1
  have hv:‖v‖=1:=by simp [v,EuclideanSpace.norm_single]
  have hl:=Matrix.l2_opNorm_mulVec A v
  rw [hv,mul_one] at hl
  let w:EuclideanSpace ℂ (Slot n):=(WithLp.equiv 2 (Slot n→ℂ)).symm (A*ᵥ fun j=>v j)
  have hw:w i=A i j:=by
    simp [w,v,Matrix.mulVec,dotProduct,EuclideanSpace.single_apply,mul_ite]
  exact hw ▸ (PiLp.norm_apply_le w i).trans hl

theorem original_polarity_tail (H:Op n)(R:ℕ)(h:‖slack H‖≤qBound):
    ‖polarity H-partialPolarity H R‖≤
      (‖H‖/16)*(qBound^R*(1-qBound)⁻¹):=by
  let z:ℕ→Op n:=fun k=>(signCoeff k:ℂ) • (slack H)^k
  have hs:Summable z:=polarity_series_summable H h
  have hz (k:ℕ):‖z (k+R)‖≤qBound^(k+R):=by
    rw [show z (k+R)=(signCoeff (k+R):ℂ) • (slack H)^(k+R) from rfl,
      norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one _)).trans
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h _))
  have hq0:0≤qBound:=by norm_num [qBound]
  have hq1:qBound<1:=by norm_num [qBound]
  have hg:Summable (fun k:ℕ=>qBound^(k+R)):=
    (summable_nat_add_iff R).2 (summable_geometric_of_lt_one hq0 hq1)
  have hn:Summable (fun k:ℕ=>‖z (k+R)‖):=
    hg.of_nonneg_of_le (fun _=>norm_nonneg _) hz
  have htail:‖∑' k:ℕ,z (k+R)‖≤qBound^R*(1-qBound)⁻¹:=by
    calc
      _≤∑' k:ℕ,‖z (k+R)‖:=norm_tsum_le_tsum_norm hn
      _≤∑' k:ℕ,qBound^(k+R):=hn.tsum_le_tsum hz hg
      _=qBound^R*(1-qBound)⁻¹:=by
        simp_rw [pow_add]
        rw [tsum_mul_right,tsum_geometric_of_lt_one hq0 hq1,mul_comm]
  change ‖((1/16:ℂ) • H)*(∑' k,z k)-((1/16:ℂ) • H)*(∑ k∈Finset.range R,z k)‖≤_
  rw [←mul_sub,←hs.sum_add_tsum_nat_add R,add_sub_cancel_left]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_smul,show ‖(1/16:ℂ)‖=1/16 by norm_num,one_div_mul_eq_div]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

theorem actual_AP_partialPolarity_local (U:Config n)(R:ℕ)(i j:Slot n)
    (h:SafeCone (2*R) i.1):
    partialPolarity (wilsonH U) R i j=partialPolarity (Magnetic.wilsonH U) R i j:=by
  simp only [partialPolarity,Finset.mul_sum,Matrix.sum_apply,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro r hr
  rw [actual_AP_local_polarityTerm U r i j (h.mono (by have := Finset.mem_range.mp hr; omega))]

theorem actual_AP_local_polarity_tail (U:Config n)(β:ℝ)(R:ℕ)(i j:Slot n)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)
    (h:SafeCone (2*R) i.1):
    ‖polarity (wilsonH U) i j-polarity (Magnetic.wilsonH U) i j‖≤
      ((‖wilsonH U‖+‖Magnetic.wilsonH U‖)/16)*(qBound^R*(1-qBound)⁻¹):=by
  let A:=wilsonH U
  let B:=Magnetic.wilsonH U
  have hA':‖slack A‖≤qBound:=actual_slack_admitted β U hA
  have hB':‖slack B‖≤qBound:=LatticeDag.Periodic.slack_bound hP
  have he:=actual_AP_partialPolarity_local U R i j h
  change ‖polarity A i j-polarity B i j‖≤_
  change partialPolarity A R i j=partialPolarity B R i j at he
  rw [show polarity A i j-polarity B i j=
      (polarity A-partialPolarity A R) i j-(polarity B-partialPolarity B R) i j by
        simp only [Matrix.sub_apply];rw [←he];ring]
  calc
    _≤‖(polarity A-partialPolarity A R) i j‖+‖(polarity B-partialPolarity B R) i j‖:=norm_sub_le _ _
    _≤‖polarity A-partialPolarity A R‖+‖polarity B-partialPolarity B R‖:=
      add_le_add (entry_norm_le_l2 _ i j) (entry_norm_le_l2 _ i j)
    _≤_:=by
      have ha:=original_polarity_tail A R hA'
      have hb:=original_polarity_tail B R hB'
      exact (add_le_add ha hb).trans (by change _≤((‖A‖+‖B‖)/16)*_; ring_nf; rfl)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_local_polarity_tail
