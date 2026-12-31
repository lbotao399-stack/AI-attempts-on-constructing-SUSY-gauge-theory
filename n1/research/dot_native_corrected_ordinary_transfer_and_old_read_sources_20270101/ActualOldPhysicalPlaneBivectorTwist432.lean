import ActualOldWeylEvenFlipReadCommutant432

/-! Actual 4-slot original Clifford plane twist. This is the
literal physical sorted increasing plane of Insertions(3),
with sign of permutation plus signed axis. The actual physical
spin-lift covariance premise is on gammaSpin itself. Source-only. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01
open scoped Matrix

def actualOldPlaneBivectorRead432 (p:ActualOldReadPlane432):
    Matrix (Fin 4) (Fin 4) ℂ:=
  gammaSpin p.val.1*gammaSpin p.val.2

def actualOldPlanePermutationSign432 (σ:Equiv.Perm (Fin 4))
    (p:ActualOldReadPlane432):ℂ:=
  if σ p.val.1 < σ p.val.2 then 1 else -1

set_option maxHeartbeats 3000000 in
theorem actualOldGammaSpinAnti432 (i j:Fin 4)(h:i≠j):
    gammaSpin i*gammaSpin j= -(gammaSpin j*gammaSpin i):=by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [gammaSpin,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.vecHead,Matrix.vecTail] at * <;> ring

theorem actualOldPlaneBivectorSorted432 (σ:Equiv.Perm (Fin 4))
    (p:ActualOldReadPlane432):
    gammaSpin (σ p.val.1)*gammaSpin (σ p.val.2)=
      actualOldPlanePermutationSign432 σ p •
        actualOldPlaneBivectorRead432 (actualOldReadPlaneMap432 σ p):=by
  unfold actualOldPlanePermutationSign432 actualOldPlaneBivectorRead432
    actualOldReadPlaneMap432
  split_ifs with h
  · simp [min_eq_left (le_of_lt h),max_eq_right (le_of_lt h)]
  · have ht:σ p.val.2<σ p.val.1:=
      lt_of_le_of_ne (le_of_not_gt h) (fun he=>p.property.ne (σ.injective he.symm))
    simpa [min_eq_right (le_of_lt ht),max_eq_left (le_of_lt ht),neg_smul,one_smul] using
      (actualOldGammaSpinAnti432 (σ p.val.1) (σ p.val.2) (fun e=>p.property.ne (σ.injective e)))

/-- The sign of the physical oriented plane is exactly removed
by the fixed actual gamma-bivector change of spin coordinates.
The scalar epsilon_i are the true signed-coordinate axis signs. -/
theorem actualOldPlaneBivectorTwistCovariance432
    (S:Matrix (Fin 4) (Fin 4) ℂ)(σ:Equiv.Perm (Fin 4))(eps:Fin 4→ℂ)
    (hs:∀i,S*gammaSpin i=(eps i) • (gammaSpin (σ i)*S))
    (p:ActualOldReadPlane432):
    S*actualOldPlaneBivectorRead432 p=
      (eps p.val.1*eps p.val.2*actualOldPlanePermutationSign432 σ p) •
        (actualOldPlaneBivectorRead432 (actualOldReadPlaneMap432 σ p)*S):=by
  unfold actualOldPlaneBivectorRead432
  calc
    _=(S*gammaSpin p.val.1)*gammaSpin p.val.2:=by noncomm_ring
    _=((eps p.val.1) • (gammaSpin (σ p.val.1)*S))*gammaSpin p.val.2:=by rw [hs]
    _=(eps p.val.1) • (gammaSpin (σ p.val.1)*(S*gammaSpin p.val.2)):=by
      rw [Matrix.smul_mul,Matrix.mul_assoc]
    _=(eps p.val.1) • (gammaSpin (σ p.val.1)*
        ((eps p.val.2) • (gammaSpin (σ p.val.2)*S))) :=by rw [hs]
    _=(eps p.val.1*eps p.val.2) •
        ((gammaSpin (σ p.val.1)*gammaSpin (σ p.val.2))*S):=by
      rw [Matrix.mul_smul,smul_smul,Matrix.mul_assoc]
    _=_:=by
      rw [actualOldPlaneBivectorSorted432,Matrix.smul_mul,smul_smul]
      rfl

end XuGap
#print axioms XuGap.actualOldPlaneBivectorTwistCovariance432
