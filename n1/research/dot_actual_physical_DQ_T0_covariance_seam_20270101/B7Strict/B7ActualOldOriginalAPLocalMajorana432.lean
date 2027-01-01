import B7ActualOldOriginalAPActualConeGeometry432

/-! Exact actual spinJ signed one-coordinate partner transports the
same-link uniform polarity estimate to original physical Majorana kernel
entries with no volume or extra spin-factor loss. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def partnerSpin : Fin 4→Fin 4:=![1,0,3,2]
def partnerSign : Fin 4→ℂ:=![1,-1,1,-1]
def partnerSlot (i:Slot n):Slot n:=(i.1,partnerSpin i.2.1,i.2.2)

theorem partnerSign_norm (i:Fin 4):‖partnerSign i‖=1:=by
  fin_cases i <;> norm_num [partnerSign]

theorem spinJ_signed_entry (i j:Fin 4):
    spinJ i j=if j=partnerSpin i then partnerSign i else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [spinJ,partnerSpin,partnerSign] <;> decide

theorem liftSpinJ_signed_entry (i j:Slot n):
    liftSpin (n:=n) spinJ i j=if j=partnerSlot i then partnerSign i.2.1 else 0:=by
  classical
  simp only [liftSpin,spinJ_signed_entry,partnerSlot]
  by_cases h:j=(i.1,partnerSpin i.2.1,i.2.2)
  · subst j
    simp
  · have h2:¬(i.1=j.1 ∧ i.2.2=j.2.2 ∧ j.2.1=partnerSpin i.2.1):=by
      intro he
      apply h
      exact Prod.ext he.1.symm (Prod.ext he.2.2 he.2.1.symm)
    by_cases hh:i.1=j.1 ∧ i.2.2=j.2.2
    · have hn:¬j.2.1=partnerSpin i.2.1:=fun he=>h2 ⟨hh.1,hh.2,he⟩
      simp only [if_pos hh,if_neg hn,if_neg h]
    · simp only [if_neg hh,if_neg h]

theorem liftSpinJ_mul_entry (A:Op n)(i j:Slot n):
    (liftSpin (n:=n) spinJ*A) i j=partnerSign i.2.1*A (partnerSlot i) j:=by
  classical
  simp [Matrix.mul_apply,liftSpinJ_signed_entry,ite_mul]

theorem charge_mul_chir : (charge:Op n)*chir = -(liftSpin (n:=n) spinJ):=by
  rw [charge,chir,liftSpin_mul,chargeSpin]
  simp only [Matrix.neg_mul,mul_assoc,grading_sq,mul_one,liftSpin_neg]

theorem actual_AP_majorana_difference (U:Config n)(m:ℝ):
    majoranaMatrix U m-Magnetic.majorana U m=
      ((1-m:ℝ):ℂ) • ((1/2:ℂ) •
        (-(liftSpin (n:=n) spinJ)*(polarity (wilsonH U)-polarity (Magnetic.wilsonH U)))):=by
  simp only [majoranaMatrix,Magnetic.majorana,massive,Magnetic.massive,overlap,Magnetic.overlap]
  rw [←mul_sub,add_sub_add_left_eq_sub,←smul_sub,←smul_sub,add_sub_add_left_eq_sub,←mul_sub]
  rw [mul_smul_comm,mul_smul_comm,←mul_assoc,charge_mul_chir]

theorem actual_AP_uniform_local_majorana_margin (U:Config n)(β m:ℝ)(R:ℕ)(i j:Slot n)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)
    (h:InteriorMargin (2*R) i.1):
    ‖majoranaMatrix U m i j-Magnetic.majorana U m i j‖≤
      512 * |1-m| * qBound^R:=by
  rw [←Matrix.sub_apply,actual_AP_majorana_difference]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.neg_mul,Matrix.neg_apply,liftSpinJ_mul_entry,
    Matrix.sub_apply,norm_mul,norm_neg,partnerSign_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht:=actual_AP_uniform_local_polarity_margin U β R (partnerSlot i) j hA hP h
  have hhalf:‖(1/2:ℂ)‖=1/2:=by norm_num
  rw [hhalf]
  calc
    _ ≤ |1-m| * ((1/2)*(1024*qBound^R)):=by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num)) (abs_nonneg _)
    _=_:=by ring

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_uniform_local_majorana_margin
