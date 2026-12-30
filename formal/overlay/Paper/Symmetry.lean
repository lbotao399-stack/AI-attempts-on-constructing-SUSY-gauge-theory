import Paper.Step02
import Paper.Pfaffian

/-! # The mass term and the symmetries of the overlap operator -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The charge conjugation matrix. -/
def chargeConj : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0; -1,0,0,0; 0,0,0,-1; 0,0,1,0]
/-- The overlap operator with mass `m`; the massless operator is `m = 0`. -/
noncomputable def massive {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (m : ℝ) : FieldOp N :=
  m • 1 + (1-m) • overlap cut U
/-- The pairs of spin components `(0,1)` and `(3,2)` at each site and colour. -/
def pairs (N : ℕ+) : (Lattice N × Fin 3 × Bool) × Bool ≃ Component N where
  toFun p := (p.1.1,(match p.1.2.2, p.2 with | true, false => 0 | true, true => 1 | false, false => 3 | false, true => 2),p.1.2.1)
  invFun q := match q.2.1 with
    | 0 => ((q.1,q.2.2,true),false) | 1 => ((q.1,q.2.2,true),true)
    | 2 => ((q.1,q.2.2,false),true) | 3 => ((q.1,q.2.2,false),false)
  left_inv := by rintro ⟨⟨x,a,c⟩,b⟩; cases c <;> cases b <;> rfl
  right_inv := by rintro ⟨x,s,a⟩; fin_cases s <;> rfl

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
/-- `spinJ`: with complex conjugation it commutes with the gamma matrices. -/
def realForm : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-1,0]

lemma spin_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) : onSpin (N:=N) A*onSpin B=onSpin (A*B) := by
  rw [← spin_is,← spin_is,YM.CF.Lat.spin_mul,spin_is]
lemma spin_one : onSpin (N:=N) 1=1 := by rw [← spin_is,YM.CF.Lat.spin_one]
lemma spin_neg (A : Matrix (Fin 4) (Fin 4) ℂ) : onSpin (N:=N) (-A)=-onSpin A := by
  rw [← spin_is,YM.CF.Lat.spin_neg,spin_is]
lemma spin_transpose (A : Matrix (Fin 4) (Fin 4) ℂ) : (onSpin (N:=N) A)ᵀ=onSpin Aᵀ := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases h : x=y
  · subst h; simp [onSpin,Matrix.one_apply,eq_comm]
  simp [onSpin,h,Ne.symm h]
lemma spin_conj (A : Matrix (Fin 4) (Fin 4) ℂ) : (onSpin (N:=N) A).map star=onSpin (A.map star) := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases h : x=y <;> by_cases k : a=b <;> simp [onSpin,h,k,Matrix.one_apply]
lemma spin_hop (A : Matrix (Fin 4) (Fin 4) ℂ) (i) : onSpin A*hopping cut U i=hopping cut U i*onSpin A := by
  rw [← spin_is,← shift_is]; exact YM.CF.Lat.spin_shift adjointHom U cut A i
lemma hop_conj (i) : (hopping cut U i).map star=hopping cut U i := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  have r : (starRingEnd ℂ) (adjoint (U (x,i)) a b)=adjoint (U (x,i)) a b := adjoint_real (U (x,i)) a b
  simp only [hopping,Matrix.map_apply,Matrix.of_apply]
  by_cases k : s=t
  · subst k; split_ifs <;> simp [r]
  split_ifs <;> simp [Matrix.one_apply_ne k]
lemma hop_transpose (i) : (hopping cut U i)ᵀ=star (hopping cut U i) := by
  conv_rhs => rw [← hop_conj]
  ext p q; simp
lemma hop_star_transpose (i) : (star (hopping cut U i))ᵀ=hopping cut U i := by rw [← hop_transpose,transpose_transpose]
lemma hop_star_conj (i) : (star (hopping cut U i)).map star=star (hopping cut U i) := by
  rw [← hop_transpose]; ext p q; exact congrFun (congrFun (hop_conj cut U i) q) p
lemma spin_hop_star (A : Matrix (Fin 4) (Fin 4) ℂ) (i) :
    onSpin A*star (hopping cut U i)=star (hopping cut U i)*onSpin A := by
  have := congrArg transpose (spin_hop cut U Aᵀ i)
  simpa [transpose_mul,spin_transpose,hop_transpose] using this.symm

lemma gamma_charge (i) : (gamma i)ᵀ*chargeConj=-(chargeConj*gamma i) := by
  fin_cases i <;> ext s t <;> fin_cases s <;> fin_cases t <;> simp [gamma,chargeConj,Matrix.mul_apply,Fin.sum_univ_four]
lemma five_charge : gammaFive*chargeConj=chargeConj*gammaFive := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [gammaFive,chargeConj,Matrix.mul_apply,Fin.sum_univ_four]
lemma five_sq : gammaFive*gammaFive=1 := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [gammaFive,Matrix.mul_apply,Fin.sum_univ_four]
lemma five_transpose : gammaFiveᵀ=gammaFive := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [gammaFive]
lemma five_conj : gammaFive.map star=gammaFive := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [gammaFive]
lemma gamma_real (i) : realForm*(gamma i).map star=gamma i*realForm := by
  fin_cases i <;> ext s t <;> fin_cases s <;> fin_cases t <;> simp [gamma,realForm,Matrix.mul_apply,Fin.sum_univ_four]
lemma five_real : realForm*gammaFive=gammaFive*realForm := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [gammaFive,realForm,Matrix.mul_apply,Fin.sum_univ_four]
lemma charge_real : chargeConj*realFormᵀ=realFormᵀ*chargeConj := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [chargeConj,realForm,Matrix.mul_apply,Fin.sum_univ_four]
lemma charge_conj : chargeConj.map star=chargeConj := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [chargeConj]
lemma real_unit : realFormᵀ*realForm=1 := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [realForm,Matrix.mul_apply,Fin.sum_univ_four]
lemma charge_skew : chargeConjᵀ=-chargeConj := by
  ext s t; fin_cases s <;> fin_cases t <;> simp [chargeConj]

lemma charge_pairing : onSpin (N:=N) chargeConj=pairing (pairs N) := by
  ext p q
  obtain ⟨⟨⟨x,a,c⟩,b⟩,rfl⟩ := (pairs N).surjective p
  obtain ⟨⟨⟨y,a',c'⟩,b'⟩,rfl⟩ := (pairs N).surjective q
  rw [pairing_apply]
  by_cases hx : x=y
  · subst hx
    by_cases ha : a=a'
    · subst ha
      cases c <;> cases b <;> cases c' <;> cases b' <;> simp [onSpin,pairs,chargeConj]
    simp [onSpin,pairs,ha]
  simp [onSpin,pairs,hx]

lemma wilson_transpose : (wilson cut U)ᵀ*onSpin chargeConj=onSpin chargeConj*wilson cut U := by
  unfold wilson
  simp only [transpose_add,transpose_neg,transpose_one,transpose_sum,transpose_sub,transpose_smul,transpose_mul,
    hop_transpose,hop_star_transpose,spin_transpose,add_mul,mul_add,neg_mul,mul_neg,one_mul,mul_one,Finset.sum_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (1/2:ℝ)•(star (hopping cut U i)-hopping cut U i)*onSpin (gamma i)ᵀ*onSpin chargeConj=
      onSpin chargeConj*(onSpin (gamma i)*((1/2:ℝ)•(hopping cut U i-star (hopping cut U i)))) := by
    rw [mul_assoc,spin_mul,gamma_charge,spin_neg,← mul_assoc,spin_mul]
    simp only [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,mul_neg,spin_hop,spin_hop_star]
    module
  rw [h]; congr 1
  simp only [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,spin_hop,spin_hop_star]
  module
lemma wilson_conj : onSpin realForm*(wilson cut U).map star=wilson cut U*onSpin realForm := by
  have e : (wilson cut U).map star=-1+∑ i, ((1-(1/2:ℝ)•(hopping cut U i+star (hopping cut U i)))+
      onSpin ((gamma i).map star)*((1/2:ℝ)•(hopping cut U i-star (hopping cut U i)))) := by
    have h : ∀ A : FieldOp N, A.map star=(starRingEnd ℂ).mapMatrix A := fun _ => rfl
    have hs : ∀ (r : ℝ) (A : FieldOp N), (starRingEnd ℂ).mapMatrix (r•A)=r•(starRingEnd ℂ).mapMatrix A := by
      intro r A; ext p q; simp
    unfold wilson
    simp only [h,map_add,map_neg,map_one,map_sum,map_sub,map_mul,hs]
    simp only [← h,hop_conj,hop_star_conj,spin_conj]
  rw [e]; unfold wilson
  simp only [add_mul,mul_add,neg_mul,mul_neg,one_mul,mul_one,Finset.sum_mul,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,spin_mul,gamma_real,← spin_mul]
  simp only [mul_assoc,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,spin_hop,spin_hop_star]
  have s : ∀ T : FieldOp N, onSpin (gamma i)*T=T*onSpin (gamma i) →
      onSpin (gamma i)*(T*onSpin realForm)=T*(onSpin (gamma i)*onSpin realForm) := fun T hT => by
    rw [← mul_assoc,hT,mul_assoc]
  rw [s _ (spin_hop cut U _ i),s _ (spin_hop_star cut U _ i)]

lemma conj_half (A : FieldOp N) : ((1/2:ℝ)•(1+A)).map star=(1/2:ℝ)•(1+A.map star) := by
  have h : ∀ A : FieldOp N, A.map star=(starRingEnd ℂ).mapMatrix A := fun _ => rfl
  have hs : ∀ r : ℝ, (starRingEnd ℂ).mapMatrix (r•(1+A))=r•(starRingEnd ℂ).mapMatrix (1+A) := by
    intro r; ext p q; simp
  rw [h,hs,map_add,map_one,← h]
/-- `Dᵀ C = C D`. -/
theorem overlap_transpose (h : Regular U) : (overlap cut U)ᵀ*onSpin chargeConj=onSpin chargeConj*overlap cut U := by
  obtain ⟨p,hp⟩ := cfc_is_polynomial (hermitianWilson cut U)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut U h).1) Real.sign
  have a : (hermitianWilson cut U)ᵀ*(onSpin gammaFive*onSpin chargeConj)=
      (onSpin gammaFive*onSpin chargeConj)*hermitianWilson cut U := by
    unfold hermitianWilson
    rw [transpose_mul,spin_transpose,five_transpose,mul_assoc,← mul_assoc (onSpin gammaFive) (onSpin gammaFive),
      spin_mul,five_sq,spin_one,one_mul,wilson_transpose,spin_mul,five_charge,← mul_assoc,spin_mul,mul_assoc chargeConj,
      five_sq,mul_one]
  have b := intertwine_aeval a p
  unfold overlap
  rw [hp,transpose_smul,transpose_add,transpose_one,transpose_mul,transpose_aeval,spin_transpose,five_transpose,
    smul_mul_assoc,add_mul,one_mul,mul_assoc,b,mul_smul_comm,mul_add,mul_one,← mul_assoc,spin_mul,spin_mul,five_charge]
/-- `D` commutes with an antiunitary map. -/
theorem overlap_conj (h : Regular U) : onSpin realForm*(overlap cut U).map star=overlap cut U*onSpin realForm := by
  obtain ⟨p,hp⟩ := cfc_is_polynomial (hermitianWilson cut U)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut U h).1) Real.sign
  have m : ∀ A B : FieldOp N, (A*B).map star=A.map star*B.map star := fun A B => (starRingEnd ℂ).mapMatrix.map_mul A B
  have a : hermitianWilson cut U*onSpin realForm=onSpin realForm*(hermitianWilson cut U).map star := by
    unfold hermitianWilson
    rw [m,spin_conj,five_conj,mul_assoc,← wilson_conj,← mul_assoc,← mul_assoc,spin_mul,spin_mul,five_real]
  have b := intertwine_aeval a p
  have e : (overlap cut U).map star=(1/2:ℝ)•(1+onSpin gammaFive*Polynomial.aeval ((hermitianWilson cut U).map star) p) := by
    unfold overlap
    rw [hp,conj_half,m,spin_conj,five_conj,conj_aeval]
  rw [e]; unfold overlap
  rw [hp,mul_smul_comm,mul_add,mul_one,← mul_assoc,spin_mul,five_real,← spin_mul,mul_assoc,← b,smul_mul_assoc,add_mul,one_mul,mul_assoc]
end Paper
