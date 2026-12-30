import Paper.ZeroMode

/-! # The sign of the Pfaffian -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- The integral over the gluino at fixed gauge field: the Pfaffian of `C D_m + J`, normalized to one for
`D = 1`, `J = 0`. The matrix `J` is a source for pairs of gluino fields. -/
noncomputable def gluinoIntegral (m : ℝ) (J : FieldOp N) : ℂ :=
  pfaffian (pairs N) (onSpin chargeConj * massive cut U m + J) / pfaffian (pairs N) (onSpin chargeConj)

lemma charge_ne : pfaffian (pairs N) (onSpin chargeConj)≠0 := by rw [charge_pairing]; exact pfaffian_pairing _
lemma overlap_form (h : Regular U) : ∃ V : FieldOp N, star V*V=1 ∧ V*star V=1 ∧ overlap cut U=(1/2:ℝ) • (1+V) := by
  have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
  have a := s.polar_square
  have b : star _=_ := s.polar_star
  rw [polarity_is s,hermitian_is] at a b
  have c : star (onSpin (N:=N) gammaFive)=onSpin gammaFive := by
    rw [← spin_is,YM.CF.Lat.spin_adj]; congr 1; exact YM.CF.gradingAdj
  have d : onSpin (N:=N) gammaFive*onSpin gammaFive=1 := by rw [spin_mul,five_sq,spin_one]
  refine ⟨_,?_,?_,rfl⟩
  · rw [star_mul,b,c,mul_assoc,← mul_assoc (onSpin gammaFive),d,one_mul,a]
  · rw [star_mul,b,c,mul_assoc,← mul_assoc (cfc _ _),a,one_mul,d]
lemma massive_form (h : Regular U) (m : ℝ) : ∃ V : FieldOp N, star V*V=1 ∧ V*star V=1 ∧
    massive cut U m=((1+m)/2) • 1+((1-m)/2) • V := by
  obtain ⟨V,a,b,c⟩ := overlap_form cut U h
  refine ⟨V,a,b,?_⟩
  unfold massive; rw [c]; module
lemma massive_normal (h : Regular U) (m : ℝ) : IsStarNormal (massive cut U m) := by
  obtain ⟨V,a,b,c⟩ := massive_form cut U h m
  rw [c]; constructor
  change star _*_=_*star _
  simp only [star_add,star_smul,star_one,star_trivial,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,a,b]
  module
lemma massive_transpose (h : Regular U) (m : ℝ) : (massive cut U m)ᵀ*onSpin chargeConj=onSpin chargeConj*massive cut U m := by
  unfold massive
  rw [transpose_add,transpose_smul,transpose_smul,transpose_one,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,overlap_transpose cut U h,one_mul,mul_one]
lemma massive_conj (h : Regular U) (m : ℝ) : onSpin realForm*(massive cut U m).map star=massive cut U m*onSpin realForm := by
  have e : (massive cut U m).map star=m • 1+(1-m) • (overlap cut U).map star := by
    have g : ∀ A : FieldOp N, A.map star=(starRingEnd ℂ).mapMatrix A := fun _ => rfl
    have hs : ∀ (r : ℝ) (A : FieldOp N), (starRingEnd ℂ).mapMatrix (r • A)=r • (starRingEnd ℂ).mapMatrix A := by
      intro r A; ext p q; simp
    unfold massive; rw [g,map_add,hs,hs,map_one,← g]
  rw [e]; unfold massive
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,overlap_conj cut U h,one_mul,mul_one]
/-- `C D_m` is antisymmetric. -/
lemma massive_skew (h : Regular U) (m : ℝ) : (onSpin chargeConj*massive cut U m)ᵀ=-(onSpin chargeConj*massive cut U m) := by
  rw [transpose_mul,spin_transpose,charge_skew,spin_neg,mul_neg,massive_transpose cut U h]

lemma pfaffian_conj {ι n : Type*} [Fintype ι] [DecidableEq ι] (e : ι × Bool ≃ n) (A : Matrix n n ℂ) :
    pfaffian e (A.map star)=star (pfaffian e A) := by
  unfold pfaffian; rw [star_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [star_mul',star_prod]; simp
lemma pfaffian_real (h : Regular U) (m : ℝ) : star (pfaffian (pairs N) (onSpin chargeConj*massive cut U m))=
    det (onSpin (N:=N) realForm)*pfaffian (pairs N) (onSpin chargeConj*massive cut U m) := by
  have j : onSpin (N:=N) realFormᵀ*onSpin realForm=1 := by rw [spin_mul,real_unit,spin_one]
  have a : (massive cut U m).map star=onSpin realFormᵀ*massive cut U m*onSpin realForm := by
    rw [mul_assoc,← massive_conj cut U h,← mul_assoc,j,one_mul]
  have g : (onSpin chargeConj*massive cut U m).map star=(onSpin (N:=N) chargeConj).map star*(massive cut U m).map star :=
    (starRingEnd ℂ).mapMatrix.map_mul _ _
  rw [← pfaffian_conj,← pfaffian_congr,g,spin_conj,charge_conj,a,spin_transpose,← mul_assoc,← mul_assoc,spin_mul,charge_real,
    ← spin_mul,mul_assoc (onSpin realFormᵀ)]
lemma massive_one : massive cut U 1=1 := by unfold massive; simp
lemma gluino_real (h : Regular U) (m : ℝ) : star (gluinoIntegral cut U m 0)=gluinoIntegral cut U m 0 := by
  unfold gluinoIntegral
  have a := pfaffian_real cut U h m
  have b := pfaffian_real cut U h 1
  rw [massive_one,mul_one] at b
  rw [add_zero,star_div₀,a,b]
  have d : det (onSpin (N:=N) realForm)≠0 := by
    intro z; rw [z,zero_mul] at b
    exact charge_ne (star_eq_zero.mp b )
  exact mul_div_mul_left _ _ d
lemma gluino_sq (h : Regular U) (m : ℝ) : gluinoIntegral cut U m 0^2=det (massive cut U m) := by
  unfold gluinoIntegral
  rw [add_zero,div_pow,pfaffian_sq _ _ _ (massive_normal cut U h m) (massive_transpose cut U h m)]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 charge_ne)
lemma massive_det (h : Regular U) {m : ℝ} (hm : 0 < m) : det (massive cut U m)≠0 := by
  intro z
  obtain ⟨v,h0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  obtain ⟨V,a,-,c⟩ := massive_form cut U h m
  rw [c,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hv
  have iso : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v)=star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,← Matrix.star_eq_conjTranspose,a,Matrix.vecMul_one]
  have e : ((1+m)/2) • v=-(((1-m)/2) • (V *ᵥ v)) := eq_neg_of_add_eq_zero_left hv
  have f := congrArg (fun x : Component N → ℂ => star x ⬝ᵥ x) e
  simp only [star_neg,star_smul,star_trivial,neg_dotProduct,dotProduct_neg,neg_neg,smul_dotProduct,dotProduct_smul,iso,smul_smul] at f
  have p : star v ⬝ᵥ v≠0 := fun q => h0 (dotProduct_star_self_eq_zero.mp q)
  have f : (((1+m)/2*((1+m)/2)-(1-m)/2*((1-m)/2)) : ℝ) • (star v ⬝ᵥ v)=0 := by
    rw [sub_smul,f,smul_neg,neg_neg,smul_smul,sub_self]
  have g := (smul_eq_zero.mp f).resolve_right p
  nlinarith
lemma pfaffian_continuous {ι n : Type*} [Fintype ι] [DecidableEq ι] (e : ι × Bool ≃ n) :
    Continuous fun A : Matrix n n ℂ => pfaffian e A := by
  unfold pfaffian
  exact continuous_finset_sum _ fun s _ => continuous_const.mul (continuous_finset_prod _ fun i _ => continuous_id.matrix_elem _ _)
lemma gluino_continuous (J : FieldOp N) : Continuous fun m : ℝ => gluinoIntegral cut U m J := by
  unfold gluinoIntegral massive
  refine ((pfaffian_continuous _).comp ?_).div_const _
  exact (continuous_const.mul ((continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul continuous_const))).add continuous_const
/-- The sign does not change while the mass decreases from one to zero. -/
theorem gluino_pos (h : Regular U) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) : 0<gluinoIntegral cut U m 0 := by
  let f : ℝ → ℝ := fun t => (gluinoIntegral cut U t 0).re
  have hf : Continuous f := Complex.continuous_re.comp (gluino_continuous cut U 0)
  have im : ∀ t, (gluinoIntegral cut U t 0).im=0 := fun t => Complex.conj_eq_iff_im.mp (gluino_real cut U h t)
  have ne : ∀ t, 0<t → f t≠0 := fun t ht z => by
    have : gluinoIntegral cut U t 0=0 := Complex.ext z (im t)
    apply massive_det cut U h ht
    rw [← gluino_sq cut U h,this]; simp
  have one : f 1=1 := by
    simp only [f,gluinoIntegral,massive_one,mul_one,add_zero,div_self charge_ne,Complex.one_re]
  have pos : 0<f m := by
    by_contra hn
    have := intermediate_value_Icc h1 hf.continuousOn
    obtain ⟨t,ht,z⟩ := this ⟨not_lt.mp hn,by rw [one]; exact zero_le_one⟩
    exact ne t (h0.trans_le ht.1) z
  rw [Complex.lt_def]; exact ⟨pos,(im m).symm⟩
theorem gluino_nonneg (h : Regular U) : 0 ≤ gluinoIntegral cut U 0 0 := by
  rw [Complex.le_def]
  refine ⟨?_,(Complex.conj_eq_iff_im.mp (gluino_real cut U h 0)).symm⟩
  have c : ContinuousWithinAt (fun t => (gluinoIntegral cut U t 0).re) (Set.Ioi 0) 0 :=
    (Complex.continuous_re.comp (gluino_continuous cut U 0)).continuousWithinAt
  refine ge_of_tendsto c ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α:=ℝ))] with t ht
  exact (Complex.lt_def.mp (gluino_pos cut U h ht.1 ht.2)).1.le
theorem gluino_free : 0<gluinoIntegral cut (trivialField N) 0 0 := by
  refine lt_of_le_of_ne (gluino_nonneg cut _ trivial_regular) fun z => ?_
  have := gluino_sq cut (trivialField N) trivial_regular 0
  rw [← z] at this
  apply free_det cut
  have e : massive cut (trivialField N) 0=overlap cut (trivialField N) := by unfold massive; simp
  rw [← e,← this]; simp
end Paper
