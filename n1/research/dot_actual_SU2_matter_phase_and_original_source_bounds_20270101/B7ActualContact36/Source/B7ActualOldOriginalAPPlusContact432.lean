import B7ActualOldOriginalAPMassiveCircle432

/-! Original chiral local inverse trace = universal contact plus the
positive-mass local inverse-energy trace. The universal term cancels in
true separately normalized A/P laws; the residual is a nearzero source. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign XuGap.ActualU2GWAlgebra
open LatticeGap Recon.Flux
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {n:ℕ}[NeZero n]

def chirSign (i:Slot n):ℂ:=(![1,1,-1,-1] : Fin 4→ℂ) i.2.1

theorem chirSign_sq (i:Slot n):chirSign i*chirSign i=1:=by
  rcases i with ⟨x,σ,b⟩
  unfold chirSign
  fin_cases σ <;> norm_num

theorem actual_chir_diagonal : (chir:Op n)=Matrix.diagonal chirSign:=by
  ext i j
  have hspin:∀α γ:Fin 4,gradingSpin α γ=if α=γ then (![1,1,-1,-1]:Fin 4→ℂ) α else 0:=by
    intro α γ
    fin_cases α <;> fin_cases γ <;> norm_num [gradingSpin] <;> decide
  simp only [chir,liftSpin,hspin,Matrix.diagonal_apply,chirSign]
  by_cases h:i=j
  · subst j;simp
  · have hn:¬(i.1=j.1 ∧ i.2.2=j.2.2 ∧ i.2.1=j.2.1):=by
      intro hh;exact h (Prod.ext hh.1 (Prod.ext hh.2.2 hh.2.1))
    by_cases hh:i.1=j.1 ∧ i.2.2=j.2.2
    · have hne:i.2.1≠j.2.1:=fun he=>hn ⟨hh.1,hh.2,he⟩
      simp [hh,hne,h]
    · simp [hh,h]

theorem actual_chir_conj_diagonal (A:Op n)(i:Slot n):
    (((chir:Op n)*A*(chir:Op n)):Op n) i i=A i i:=by
  rw [actual_chir_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul]
  calc
    _=A i i*(chirSign i*chirSign i):=by ring
    _=_:=by rw [chirSign_sq,mul_one]

theorem actual_inverse_gamma (D:Op n)(hu:IsUnit D)(h:star D=chir*D*chir):
    star D⁻¹=chir*D⁻¹*chir:=by
  have hγ:(chir:Op n)⁻¹=chir:=Matrix.inv_eq_left_inv actual_chir_sq
  have hDr:D*D⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hst:star D⁻¹*star D=1:=by rw [←star_mul,hDr,star_one]
  have he:(star D)⁻¹=star D⁻¹:=Matrix.inv_eq_left_inv hst
  rw [←he,h,Matrix.mul_inv_rev,Matrix.mul_inv_rev,hγ,mul_assoc]

theorem actual_P_massive_gamma (U:Config n)(β m:ℝ)(h:Magnetic.gaugeDensity β U≠0):
    star (Magnetic.massive U m)=chir*Magnetic.massive U m*chir:=by
  have hv:star (Magnetic.overlap U)=chir*Magnetic.overlap U*chir:=by
    unfold Magnetic.overlap
    rw [star_smul,star_add,star_one,star_mul,actual_chir_star,(fluxUnitary n β U h).1]
    rw [show star (1/2:ℂ)=1/2 by norm_num]
    simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul]
    rw [actual_chir_sq,←mul_assoc,actual_chir_sq,one_mul]
  unfold Magnetic.massive
  have hs (t:ℝ):star (t:ℂ)=(t:ℂ):=Complex.conj_ofReal t
  simp only [star_add,star_smul,star_one,hs,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]
  rw [hv,actual_chir_sq]

theorem localPlusTrace_add (A B:Op n)(x:Site n):
    localPlusTrace (A+B) x=localPlusTrace A x+localPlusTrace B x:=by
  unfold localPlusTrace
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Matrix.add_apply]
  abel

theorem localPlusTrace_smul (c:ℂ)(A:Op n)(x:Site n):
    localPlusTrace (c • A) x=c*localPlusTrace A x:=by
  unfold localPlusTrace
  simp only [Matrix.smul_apply,smul_eq_mul,←mul_add,←Finset.mul_sum]

theorem localPlusTrace_one (x:Site n):localPlusTrace (1:Op n) x=6:=by
  norm_num [localPlusTrace,Matrix.one_apply,Fin.sum_univ_three]

theorem localPlusTrace_gamma_star (R:Op n)(x:Site n)(h:star R=chir*R*chir):
    localPlusTrace (star R) x=localPlusTrace R x:=by
  rw [h]
  unfold localPlusTrace
  apply Finset.sum_congr rfl
  intro b hb
  rw [actual_chir_conj_diagonal,actual_chir_conj_diagonal]

theorem actual_plus_trace_contact_generic (R:Op n)(m:ℝ)(x:Site n)(hm:0≤m)
    (hgamma:star R=chir*R*chir)
    (hcircle:(((1+m:ℝ):ℂ) • (R+star R))=(2:ℂ) • ((1:Op n)+(m:ℂ) • (star R*R))):
    localPlusTrace R x=((6:ℂ)+(m:ℂ)*localPlusTrace (star R*R) x)/((1+m:ℝ):ℂ):=by
  have h:=congrArg (fun X:Op n=>localPlusTrace X x) hcircle
  simp only [localPlusTrace_smul,localPlusTrace_add,localPlusTrace_one,localPlusTrace_gamma_star R x hgamma] at h
  have hz:((1+m:ℝ):ℂ)≠0:=by exact_mod_cast (by linarith : 1+m≠0)
  apply (eq_div_iff hz).mpr
  linear_combination h / 2

theorem actual_A_plus_trace_contact (U:Config n)(β m:ℝ)(x:Site n)
    (h:gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    localPlusTrace (massive U m)⁻¹ x=((6:ℂ)+(m:ℂ)*localPlusTrace (star (massive U m)⁻¹*(massive U m)⁻¹) x)/((1+m:ℝ):ℂ):=by
  apply actual_plus_trace_contact_generic _ m x hm.le
  · exact actual_inverse_gamma _ (actual_A_massive_inverse β m U h hm hm1).1 (massive_star β U h m)
  · exact actual_A_inverse_energy_circle U β m h hm hm1

theorem actual_P_plus_trace_contact (U:Config n)(β m:ℝ)(x:Site n)
    (h:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1):
    localPlusTrace (Magnetic.massive U m)⁻¹ x=((6:ℂ)+(m:ℂ)*localPlusTrace (star (Magnetic.massive U m)⁻¹*(Magnetic.massive U m)⁻¹) x)/((1+m:ℝ):ℂ):=by
  apply actual_plus_trace_contact_generic _ m x hm.le
  · exact actual_inverse_gamma _ (actual_P_massive_inverse β m U h hm hm1).1 (actual_P_massive_gamma U β m h)
  · exact actual_P_inverse_energy_circle U β m h hm hm1
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_plus_trace_contact
#print axioms B7ActualOldOriginalObsGauge.actual_P_plus_trace_contact
