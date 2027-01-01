import B7ActualOldOriginalAPInverseNeumannTail432

/-! True finite positive-mass original overlap inverse local matrix-entry
comparison. Original complement contraction controls Neumann tail;
normalized finite-range approximants control common interior rows. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]

theorem inversePrefix_error (B C:Op n)(m ε:ℝ)(K:ℕ)(hm:0≤m)(hm1:m≤1)(he:0≤ε)
    (hB:‖B‖≤1)(hC:‖C‖≤1)(hBC:‖B-C‖≤ε):
    ‖inversePrefix B m K-inversePrefix C m K‖≤(K:ℝ)^2*ε:=by
  let X:Op n:=((1-m:ℝ):ℂ) • B
  let Y:Op n:=((1-m:ℝ):ℂ) • C
  have hm0:0≤1-m:=sub_nonneg.mpr hm1
  have hmL:1-m≤1:=by linarith
  have hx:‖X‖≤1:=by unfold X;rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm0];exact (mul_le_mul_of_nonneg_left hB hm0).trans (by simpa using hmL)
  have hy:‖Y‖≤1:=by unfold Y;rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm0];exact (mul_le_mul_of_nonneg_left hC hm0).trans (by simpa using hmL)
  have hxy:‖X-Y‖≤ε:=by
    dsimp [X,Y];rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm0]
    exact (mul_le_mul_of_nonneg_left hBC hm0).trans (by simpa using mul_le_mul_of_nonneg_right hmL he)
  change ‖(∑k∈Finset.range K,X^k)-(∑k∈Finset.range K,Y^k)‖≤_
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑k∈Finset.range K,‖X^k-Y^k‖:=norm_sum_le _ _
    _≤∑k∈Finset.range K,(K:ℝ)*ε:=Finset.sum_le_sum (fun j hj=>(contraction_power_error X Y ε he hx hy hxy j).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hj).le) he))
    _=_:=by simp;ring

theorem actual_AP_inversePrefix_normalized_local (U:Config n)(m:ℝ)(R K:ℕ)(i j:Slot n)
    (h:SafeCone ((2*R)*K) i.1):
    inversePrefix (complementNormalized (wilsonH U) R) m K i j=
    inversePrefix (complementNormalized (Magnetic.wilsonH U) R) m K i j:=by
  simp only [inversePrefix,Matrix.sum_apply,smul_pow,Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [actual_AP_normalized_complement_power_local U R k i j (h.mono (Nat.mul_le_mul_left _ (Finset.mem_range.mp hk).le))]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.inversePrefix_tail
#print axioms B7ActualOldOriginalObsGauge.inversePrefix_error
#print axioms B7ActualOldOriginalObsGauge.actual_AP_inversePrefix_normalized_local
