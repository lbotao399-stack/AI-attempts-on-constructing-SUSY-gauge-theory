import B7ActualOldOriginalAPInverseFinitePrefix432

/-! True finite positive-mass original overlap inverse local matrix-entry
comparison. Original complement contraction controls Neumann tail;
normalized finite-range approximants control common interior rows. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign Recon.Flux LatticeGap
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]

theorem actual_AP_local_massive_inverse (U:Config n)(β m:ℝ)(R K:ℕ)(i j:Slot n)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1)
    (h:SafeCone ((2*R)*K) i.1):
    ‖(massive U m)⁻¹ i j-(Magnetic.massive U m)⁻¹ i j‖≤2*((1-m)^K/m)+4*((K:ℝ)^2* complementError R):=by
  let A:=massive U m;let P:=Magnetic.massive U m
  let BA:Op n:=1-overlap U;let BP:Op n:=1-Magnetic.overlap U
  let CA:=complementNormalized (wilsonH U) R;let CP:=complementNormalized (Magnetic.wilsonH U) R
  have heA:A=1-((1-m:ℝ):ℂ) • BA:=by unfold A BA massive;module
  have heP:P=1-((1-m:ℝ):ℂ) • BP:=by unfold P BP Magnetic.massive;module
  obtain ⟨hAu,hAn⟩:=actual_A_massive_inverse β m U hA hm hm1
  obtain ⟨hPu,hPn⟩:=actual_P_massive_inverse β m U hP hm hm1
  have hBA:‖BA‖≤1:=overlap_complement_norm β U hA
  have hBP:‖BP‖≤1:=complement_norm fluxUnitary hP
  obtain ⟨hCA,herrA⟩:=actual_A_complement_normalized_bound β U R hA
  obtain ⟨hCP,herrP⟩:=actual_P_complement_normalized_bound β U R hP
  have htA:‖A⁻¹-inversePrefix BA m K‖≤(1-m)^K/m:=inversePrefix_tail A BA m K hm hm1 hBA heA hAu hAn
  have htP:‖P⁻¹-inversePrefix BP m K‖≤(1-m)^K/m:=inversePrefix_tail P BP m K hm hm1 hBP heP hPu hPn
  have hε:0≤2* complementError R:=mul_nonneg (by norm_num) (complementError_nonneg R)
  have hAp:‖inversePrefix BA m K-inversePrefix CA m K‖≤(K:ℝ)^2*(2* complementError R):=
    inversePrefix_error BA CA m _ K hm.le hm1 hε hBA hCA herrA
  have hPp:‖inversePrefix BP m K-inversePrefix CP m K‖≤(K:ℝ)^2*(2* complementError R):=
    inversePrefix_error BP CP m _ K hm.le hm1 hε hBP hCP herrP
  have hEq:inversePrefix CA m K i j=inversePrefix CP m K i j:=actual_AP_inversePrefix_normalized_local U m R K i j h
  have hArow:‖A⁻¹ i j-inversePrefix CA m K i j‖≤(1-m)^K/m+(K:ℝ)^2*(2* complementError R):=by
    have he:A⁻¹-inversePrefix CA m K=(A⁻¹-inversePrefix BA m K)+(inversePrefix BA m K-inversePrefix CA m K):=by abel
    rw [←Matrix.sub_apply,he,Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add ((entry_norm_le_l2 _ i j).trans htA) ((entry_norm_le_l2 _ i j).trans hAp))
  have hProw:‖P⁻¹ i j-inversePrefix CP m K i j‖≤(1-m)^K/m+(K:ℝ)^2*(2* complementError R):=by
    have he:P⁻¹-inversePrefix CP m K=(P⁻¹-inversePrefix BP m K)+(inversePrefix BP m K-inversePrefix CP m K):=by abel
    rw [←Matrix.sub_apply,he,Matrix.add_apply]
    exact (norm_add_le _ _).trans (add_le_add ((entry_norm_le_l2 _ i j).trans htP) ((entry_norm_le_l2 _ i j).trans hPp))
  change ‖A⁻¹ i j-P⁻¹ i j‖≤_
  rw [show A⁻¹ i j-P⁻¹ i j=(A⁻¹ i j-inversePrefix CA m K i j)-(P⁻¹ i j-inversePrefix CP m K i j) by rw [hEq];abel]
  exact (norm_sub_le _ _).trans ((add_le_add hArow hProw).trans_eq (by ring))
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_local_massive_inverse
