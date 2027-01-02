import ActualOldStationaryPhysicalCurvatureValuePrice432

/-! The original physical Pauli read is small on a literal entry chord.
This is a field-level primitive for the exact selected bubble supplier,
not a bound on a signed sum of marked coefficients. Source-only. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
noncomputable section

theorem actualMeasuredIPauliTraceZeroJan02(a:Fin 3):
    Matrix.trace (Complex.I • Paper.pauli a)=0:=by
  fin_cases a <;>
    simp [Matrix.trace,Matrix.diag,Paper.pauli,Matrix.smul_apply,
      Fin.sum_univ_two,smul_eq_mul]

theorem actualMeasuredPauliEntryChordJan02(u:Paper.SU2)(δ:ℝ)(hδ:0≤δ)
    (h:∀i j,‖u.val i j-(1:Matrix (Fin 2) (Fin 2) ℂ) i j‖≤δ)(a:Fin 3):
    |actualStationaryPaperCurvature u a|≤2*δ:=by
  let P:Matrix (Fin 2) (Fin 2) ℂ:=Complex.I • Paper.pauli a
  let D:Matrix (Fin 2) (Fin 2) ℂ:=u.val-1
  have hp:P∈unitaryGroup (Fin 2) ℂ:=actualOldStationaryIPauliUnitary432 a
  have hd(i j:Fin 2):‖D i j‖≤δ:=h i j
  have hzero:Matrix.trace P=0:=actualMeasuredIPauliTraceZeroJan02 a
  have htr:Matrix.trace (P*D)=Matrix.trace (P*u.val):=by
    change Matrix.trace (P*(u.val-1))=_
    rw [mul_sub,mul_one,Matrix.trace_sub,hzero,sub_zero]
  have hpd(i j:Fin 2):‖(P*D) i j‖≤2*δ:=by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑e:Fin 2,δ:=Finset.sum_le_sum(fun e _=>by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) 
          (actualOldStationaryUnitaryEntryBound432 P hp i e)).trans (hd e j))
      _=2*δ:=by simp [Fin.sum_univ_two]; ring
  have hn:‖Matrix.trace (P*D)‖≤4*δ:=by
    unfold Matrix.trace Matrix.diag
    calc
      _≤∑i:Fin 2,‖(P*D) i i‖:=norm_sum_le _ _
      _≤∑i:Fin 2,2*δ:=Finset.sum_le_sum(fun i _=>hpd i i)
      _=4*δ:=by simp [Fin.sum_univ_two];ring
  have hre:|(Matrix.trace (P*D)).re|≤4*δ:=(Complex.abs_re_le_norm _).trans hn
  unfold actualStationaryPaperCurvature
  change |-(1/2:ℝ)*(Matrix.trace(P*u.val)).re|≤2*δ
  rw [←htr,abs_mul]
  norm_num
  linarith

end
end Step17Source.Occupied.Marked
