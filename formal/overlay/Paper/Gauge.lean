import Paper.Functional

/-! # Gauge transformations and the lattice chiral rotation -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The gauge transformation acting on the gluino. -/
noncomputable def rotate {N : ℕ+} (t : Lattice N → SU2) : FieldOp N :=
  of fun p q => if p.1 = q.1 then (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 * adjoint (t p.1) p.2.2 q.2.2 else 0

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (t : Lattice N → SU2)
section
open YM.CF YM.CF.Lat
lemma rotate_is : rotate t=jump (Equiv.refl (Lattice N)) fun x => color adjointHom (t x) := by
  ext ⟨x,s,a⟩ ⟨y,r,b⟩; rfl
lemma rotate_mem : star (rotate t)*rotate t=1 ∧ rotate t*star (rotate t)=1 := by
  rw [rotate_is]; exact jump_unitary _ _ fun x => color_mem _ _
lemma rotate_spin (A : Matrix (Fin 4) (Fin 4) ℂ) : onSpin A*rotate t=rotate t*onSpin A := by
  rw [rotate_is,← spin_is,YM.CF.Lat.spin,jump_mul,jump_mul]
  congr 1; funext x
  simp [color,op_kron_mul]
lemma color_hop (i) (x : Lattice N) : hop adjointHom (gaugeTransform t U) cut i x*color adjointHom (t (x+unitStep i))=
    color adjointHom (t x)*hop adjointHom U cut i x := by
  have e : gaugeTransform t U (x,i)*t (x+unitStep i)=t x*U (x,i) := inv_mul_cancel_right _ _
  unfold hop
  rw [smul_mul_assoc,mul_smul_comm,← color_mul,← color_mul,e]
lemma hop_gauge (i) : hopping cut (gaugeTransform t U) i*rotate t=rotate t*hopping cut U i := by
  rw [rotate_is,← shift_is,← shift_is]
  unfold shift
  rw [jump_mul,jump_mul,Equiv.trans_refl,Equiv.refl_trans]
  exact congrArg (jump _) (funext fun x => color_hop cut U t i x)
end
lemma hop_star_gauge (i) : star (hopping cut (gaugeTransform t U) i)*rotate t=rotate t*star (hopping cut U i) := by
  obtain ⟨a,b⟩ := rotate_mem t
  have h := congrArg star (hop_gauge cut U t i)
  rw [star_mul,star_mul] at h
  calc _ = rotate t*(star (rotate t)*star (hopping cut (gaugeTransform t U) i))*rotate t := by rw [← mul_assoc,b,one_mul]
    _ = _ := by rw [h,mul_assoc,mul_assoc,a,mul_one]
lemma wilson_gauge : wilson cut (gaugeTransform t U)*rotate t=rotate t*wilson cut U := by
  unfold wilson
  simp only [add_mul,mul_add,neg_mul,mul_neg,one_mul,mul_one,Finset.sum_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc (rotate t),← rotate_spin,mul_assoc,mul_assoc]
  simp only [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,hop_gauge,hop_star_gauge]
lemma hermitian_gauge : hermitianWilson cut (gaugeTransform t U)*rotate t=rotate t*hermitianWilson cut U := by
  unfold hermitianWilson
  rw [mul_assoc,wilson_gauge,← mul_assoc,rotate_spin,mul_assoc]
lemma plaquette_gauge (x : Lattice N) (i j) : plaquette (gaugeTransform t U) x i j=t x*plaquette U x i j*(t x)⁻¹ := by
  have h : x+unitStep j+unitStep i=x+unitStep i+unitStep j := add_right_comm _ _ _
  simp only [plaquette,gaugeTransform,h]; group
lemma plaquette_norm (x : Lattice N) (i j) :
    ‖adjoint (plaquette (gaugeTransform t U) x i j)-1‖=‖adjoint (plaquette U x i j)-1‖ := by
  have u := adjoint_unitary (t x)
  have e : adjoint (plaquette (gaugeTransform t U) x i j)-1=adjoint (t x)*(adjoint (plaquette U x i j)-1)*star (adjoint (t x)) := by
    have s : adjoint (t x)⁻¹=star (adjoint (t x)) := by
      have : adjoint (t x)*adjoint (t x)⁻¹=1 := by rw [← adjoint_mul,mul_inv_cancel,adjoint_one]
      calc _ = star (adjoint (t x))*(adjoint (t x)*adjoint (t x)⁻¹) := by rw [← mul_assoc,mem_unitaryGroup_iff'.mp u,one_mul]
        _ = _ := by rw [this,mul_one]
    rw [plaquette_gauge,adjoint_mul,adjoint_mul,s,mul_sub,sub_mul,mul_one,mem_unitaryGroup_iff.mp u]
  letI : CStarAlgebra (Matrix (Fin 3) (Fin 3) ℂ) := {}
  rw [e,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u),CStarRing.norm_mem_unitary_mul _ u]
lemma regular_gauge (h : Regular U) : Regular (gaugeTransform t U) :=
  fun x i j hij => (plaquette_norm U t x i j).le.trans (h x i j hij)
/-- `D` is gauge covariant. -/
theorem overlap_gauge (h : Regular U) : overlap cut (gaugeTransform t U)*rotate t=rotate t*overlap cut U := by
  obtain ⟨a,b⟩ := rotate_mem t
  -- the sign is a polynomial that works for both operators
  letI : CStarAlgebra (FieldOp N) := {}
  have conj : cfc Real.sign (hermitianWilson cut (gaugeTransform t U))*rotate t=rotate t*cfc Real.sign (hermitianWilson cut U) := by
    have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
    have s' := YM.CF.Lat.band adjointHom _ cut (plaq_regular _ (regular_gauge U t h))
    rw [hermitian_is] at s s'
    rw [← polarity_is s,← polarity_is s']
    have e : hermitianWilson cut (gaugeTransform t U)=YM.CF.twist ⟨rotate t,a,b⟩ (hermitianWilson cut U) := by
      rw [YM.CF.twist_formula]
      change _=rotate t*_*star (rotate t)
      rw [← hermitian_gauge,mul_assoc,b,mul_one]
    obtain ⟨V,d,hd⟩ := YM.CF.spectral_exists _ s.self
    have f : hermitianWilson cut (gaugeTransform t U)=YM.CF.spectral (⟨rotate t,a,b⟩*V) d := by
      rw [e,hd]; unfold YM.CF.spectral; rw [YM.CF.twist_formula,YM.CF.twist_formula,YM.CF.twist_formula]
      change _=(rotate t*V.val)*_*star (rotate t*V.val)
      rw [star_mul]; simp only [mul_assoc]
    rw [f,hd,YM.CF.polarity_spectral _ _ (f ▸ s'),YM.CF.polarity_spectral _ _ (hd ▸ s)]
    unfold YM.CF.spectral; rw [YM.CF.twist_formula,YM.CF.twist_formula]
    change (rotate t*V.val)*_*star (rotate t*V.val)*rotate t=rotate t*(V.val*_*star V.val)
    rw [star_mul]
    simp only [mul_assoc]
    rw [a,mul_one]
  unfold overlap
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,mul_assoc,conj,← mul_assoc,rotate_spin,mul_assoc]
lemma rotate_transpose : (rotate t)ᵀ=star (rotate t) := by
  ext ⟨x,s,a⟩ ⟨y,r,b⟩
  change (if y=x then _ else _)=star (if y=x then _ else _)
  by_cases h : y=x
  · subst h
    have q : (starRingEnd ℂ) (adjoint (t y) b a)=adjoint (t y) b a := adjoint_real (t y) b a
    by_cases k : r=s
    · subst k; simpa using q.symm
    simp [Matrix.one_apply_ne k]
  simp [h]
lemma massive_gauge (h : Regular U) (m : ℝ) : massive cut (gaugeTransform t U) m=rotate t*massive cut U m*star (rotate t) := by
  obtain ⟨a,b⟩ := rotate_mem t
  have e : massive cut (gaugeTransform t U) m*rotate t=rotate t*massive cut U m := by
    unfold massive
    rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,overlap_gauge cut U t h,one_mul,mul_one]
  rw [← e,mul_assoc,b,mul_one]
lemma pfaffian_rotate (K : FieldOp N) :
    pfaffian (pairs N) (rotate t*K*(rotate t)ᵀ)=det (rotate t)ᵀ*pfaffian (pairs N) K := by
  have := pfaffian_congr (pairs N) K (rotate t)ᵀ
  rwa [transpose_transpose] at this
lemma rotate_orthogonal : rotate t*(rotate t)ᵀ=1 := by rw [rotate_transpose]; exact (rotate_mem t).2
lemma rotate_det : det (rotate t)ᵀ=1 := by
  have one := pfaffian_rotate t (onSpin chargeConj)
  rw [← rotate_spin,mul_assoc,rotate_orthogonal,mul_one] at one
  have : (det (rotate t)ᵀ-1)*pfaffian (pairs N) (onSpin chargeConj)=0 := by linear_combination -one
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right charge_ne)
lemma source_rotate (h : Regular U) (m : ℝ) (J : FieldOp N) : onSpin chargeConj*massive cut (gaugeTransform t U) m+J=
    rotate t*(onSpin chargeConj*massive cut U m+(rotate t)ᵀ*J*rotate t)*(rotate t)ᵀ := by
  have f : rotate t*((rotate t)ᵀ*J*rotate t)*(rotate t)ᵀ=J := by
    calc _ = (rotate t*(rotate t)ᵀ)*J*(rotate t*(rotate t)ᵀ) := by simp only [mul_assoc]
      _ = J := by rw [rotate_orthogonal,one_mul,mul_one]
  rw [mul_add,add_mul,f,massive_gauge cut U t h,rotate_transpose,← mul_assoc,← mul_assoc,rotate_spin,
    mul_assoc (rotate t) (onSpin chargeConj)]
/-- The gluino integral is gauge covariant; the source rotates with the gluino. -/
theorem gluino_gauge (h : Regular U) (m : ℝ) (J : FieldOp N) :
    gluinoIntegral cut (gaugeTransform t U) m J=gluinoIntegral cut U m ((rotate t)ᵀ*J*rotate t) := by
  have e := congrArg (pfaffian (pairs N)) (source_rotate cut U t h m J)
  rw [pfaffian_rotate,rotate_det,one_mul] at e
  exact congrArg (· / pfaffian (pairs N) (onSpin chargeConj)) e
end Paper
