import Paper.Positivity
import Paper.Block

/-! # An accretive Majorana matrix

The fluctuation operator need not be normal. Multiply by the grading
before using the spectral theorem. Reality and the square identity
hold even at zero modes. Strict accretivity fixes the sign. -/

namespace Paper.Majorana
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

private lemma selfdual (C G K : Matrix n n ℂ) (g : G*G=1)
    (s : Gᵀ*C=C*G) (k : Kᵀ*C=C*K) :
    (G*K)ᵀ*(C*G)=(C*G)*(G*K) := by
  rw [transpose_mul,← mul_assoc (C*G),mul_assoc C,g,mul_one,
    ← mul_assoc, mul_assoc Kᵀ, s, mul_assoc, mul_assoc C, g, mul_one, k]

/-- The normalized Pfaffian squared equals the determinant, including for
a singular or nonnormal matrix with Hermitian graded form. -/
theorem square (e : ι × Bool ≃ n) (C G K : Matrix n n ℂ)
    (c : pfaffian e C ≠ 0) (g : G*G=1) (a : IsSelfAdjoint G)
    (s : Gᵀ*C=C*G) (h : IsSelfAdjoint (G*K)) (k : Kᵀ*C=C*K) :
    (pfaffian e (C*K)/pfaffian e C)^2 = det K := by
  have p := pfaffian_sq e (C*G) (G*K) h.isStarNormal (selfdual C G K g s k)
  rw [← mul_assoc, mul_assoc C, g, mul_one, pfaffian_sq e C G a.isStarNormal s, det_mul] at p
  have d : det G * det G = 1 := by rw [← det_mul,g,det_one]
  rw [div_pow,p,← mul_assoc,mul_right_comm (det G),d,one_mul]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 2 c)

private lemma conjugate (e : ι × Bool ≃ n) (J H : Matrix n n ℂ)
    (j : J.map star=J) (u : J*Jᵀ=1) (h : IsSelfAdjoint H) (k : Hᵀ*J=J*H) :
    star (pfaffian e (J*H)) = det Jᵀ * pfaffian e (J*H) := by
  have t : H.map star=Hᵀ := by
    ext i l
    exact congrArg (fun A : Matrix n n ℂ => A l i) h
  have m : (J*H).map star=J.map star*H.map star := (starRingEnd ℂ).mapMatrix.map_mul _ _
  rw [← pfaffian_conj, m,j,t,← pfaffian_congr,transpose_transpose,← k,
    mul_assoc J (Hᵀ*J),mul_assoc Hᵀ,u,mul_one]

/-- The congruence factor from entrywise conjugation cancels in the ratio. -/
theorem real (e : ι × Bool ≃ n) (C G K : Matrix n n ℂ)
    (c : pfaffian e C ≠ 0) (g : G*G=1) (a : IsSelfAdjoint G)
    (s : Gᵀ*C=C*G) (h : IsSelfAdjoint (G*K)) (k : Kᵀ*C=C*K)
    (j : (C*G).map star=C*G) (u : (C*G)*(C*G)ᵀ=1) :
    star (pfaffian e (C*K)/pfaffian e C) = pfaffian e (C*K)/pfaffian e C := by
  have p := conjugate e (C*G) (G*K) j u h (selfdual C G K g s k)
  have q := conjugate e (C*G) G j u a (by rw [← mul_assoc,s,mul_assoc])
  rw [← mul_assoc, mul_assoc C,g,mul_one] at p
  rw [mul_assoc C,g,mul_one] at q
  have d : det (C*G)ᵀ ≠ 0 := by
    intro z
    rw [z,zero_mul] at q
    exact c (star_eq_zero.mp q)
  rw [star_div₀,p,q,mul_div_mul_left _ _ d]

private lemma segment (K : Matrix n n ℂ) (p : ∀ v : n → ℂ, v≠0 → 0<(star v ⬝ᵥ K *ᵥ v).re)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : det ((1-t) • (1 : Matrix n n ℂ) + t • K) ≠ 0 := by
  intro z
  obtain ⟨v,hv,r⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  have f := congrArg (fun w => (star v ⬝ᵥ w).re) r
  have h : 0<(star v ⬝ᵥ v).re := (Complex.lt_def.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  simp only [add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul,dotProduct_zero,Complex.zero_re] at f
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) h.le
  rcases ht.1.eq_or_lt with e | e
  · rw [← e] at f
    linarith
  · linarith [mul_pos e (p v hv)]

set_option maxHeartbeats 600000 in
/-- Choose the orientation at the identity. The straight segment stays
strictly accretive, so the real normalized Pfaffian cannot change sign. -/
theorem positive (e : ι × Bool ≃ n) (C G K : Matrix n n ℂ)
    (c : pfaffian e C ≠ 0) (g : G*G=1) (a : IsSelfAdjoint G)
    (s : Gᵀ*C=C*G) (h : IsSelfAdjoint (G*K)) (k : Kᵀ*C=C*K)
    (j : (C*G).map star=C*G) (u : (C*G)*(C*G)ᵀ=1)
    (p : ∀ v : n → ℂ, v≠0 → 0<(star v ⬝ᵥ K *ᵥ v).re) :
    0 < pfaffian e (C*K)/pfaffian e C := by
  let L : ℝ → Matrix n n ℂ := fun t => (1-t) • (1 : Matrix n n ℂ) + t • K
  have hl (t : ℝ) : IsSelfAdjoint (G*L t) := by
    simp only [L,mul_add,mul_smul_comm,mul_one]
    change star _ = _
    rw [star_add,star_smul,star_smul,star_trivial (1-t),star_trivial t,a,h]
  have kl (t : ℝ) : (L t)ᵀ*C=C*L t := by
    simp only [L,transpose_add,transpose_smul,transpose_one,add_mul,mul_add,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one,k]
  let f : ℝ → ℂ := fun t => pfaffian e (C*L t)/pfaffian e C
  have hc : Continuous L :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hf : Continuous f :=
    ((pfaffian_continuous e).comp ((continuous_const (y:=C)).mul hc)).div_const (pfaffian e C)
  have im (t) : (f t).im=0 := Complex.conj_eq_iff_im.mp (real e C G (L t) c g a s (hl t) (kl t) j u)
  have z₀ : f 0=1 := by simp [f,L,div_self c]
  have z₁ : f 1=pfaffian e (C*K)/pfaffian e C := by simp [f,L]
  rw [← z₁,Complex.lt_def]
  refine ⟨?_,(im 1).symm⟩
  by_contra bad
  have iv := intermediate_value_Icc' (zero_le_one (α:=ℝ)) (Complex.continuous_re.comp hf).continuousOn
  obtain ⟨t,ht,r⟩ := iv (show (0:ℝ) ∈ Set.Icc (f 1).re (f 0).re from
    ⟨not_lt.mp bad, by simp [z₀]⟩)
  have zero : f t=0 := Complex.ext r (im t)
  have sq : f t ^ 2 = det (L t) := square e C G _ c g a s (hl t) (kl t)
  apply segment K p ht
  rw [zero,zero_pow (by decide : 2≠0)] at sq
  exact sq.symm

/-- A positive Pfaffian has a real logarithm equal to half the real
part of *any* logarithm of its squared value. -/
theorem half {z w : ℂ} (p : 0 < z) (h : z^2=Complex.exp w) :
    z = (Real.exp (w.re/2) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,Complex.re_eq_norm.mpr p.le]
    apply (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp
    rw [← norm_pow,h,Complex.norm_exp,pow_two,← Real.exp_add,add_halves]
  · exact (Complex.lt_def.mp p).2.symm

variable {N : ℕ+}

lemma grade :
    (onSpin (N:=N) chargeConj*onSpin gammaFive).map star=onSpin chargeConj*onSpin gammaFive ∧
    (onSpin (N:=N) chargeConj*onSpin gammaFive)*(onSpin chargeConj*onSpin gammaFive)ᵀ=1 := by
  have e : chargeConj*gammaFive=realForm := by
    ext s t
    fin_cases s <;> fin_cases t <;> simp [chargeConj,gammaFive,realForm,Matrix.mul_apply,Fin.sum_univ_four]
  have r : realForm.map star=realForm := by
    ext s t
    fin_cases s <;> fin_cases t <;> simp [realForm]
  rw [spin_mul,e,spin_conj,r,spin_transpose,spin_mul,mul_eq_one_comm.mp real_unit,spin_one]
  exact ⟨rfl,rfl⟩

/-- Input conditions for the fermion penalty are only its real symmetry
and spin independence. No normality or invertibility of the overlap
operator is required. -/
theorem penalty (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (P : FieldOp N) (pt : Pᵀ=P) (pa : star P=P)
    (ps : ∀ S, onSpin S*P=P*onSpin S)
    (p : ∀ v : Component N → ℂ, v≠0 → 0<(star v ⬝ᵥ (overlap cut U + P) *ᵥ v).re) :
    let K := overlap cut U + P
    (onSpin chargeConj*K)ᵀ=-(onSpin chargeConj*K) ∧
    0 < pfaffian (pairs N) (onSpin chargeConj*K)/pfaffian (pairs N) (onSpin chargeConj) ∧
    (pfaffian (pairs N) (onSpin chargeConj*K)/pfaffian (pairs N) (onSpin chargeConj))^2=det K := by
  have g : onSpin (N:=N) gammaFive*onSpin gammaFive=1 := by rw [spin_mul,five_sq,spin_one]
  have a : IsSelfAdjoint (onSpin (N:=N) gammaFive) := five_hermitian
  have s : (onSpin (N:=N) gammaFive)ᵀ*onSpin chargeConj=onSpin chargeConj*onSpin gammaFive := by
    rw [spin_transpose,five_transpose,five_comm]
  have t : IsSelfAdjoint (onSpin gammaFive*(overlap cut U+P)) := by
    rw [mul_add]
    apply IsSelfAdjoint.add
    · have e : onSpin gammaFive*overlap cut U=onSpin gammaFive-chiralGenerator cut U := by
        rw [chiralGenerator,mul_sub,mul_one,sub_sub_cancel]
      rw [e]
      exact a.sub (generator_hermitian cut U h)
    · change star _ = _
      rw [star_mul,pa,a,ps]
  have k : (overlap cut U+P)ᵀ*onSpin chargeConj=onSpin chargeConj*(overlap cut U+P) := by
    rw [transpose_add,pt,add_mul,mul_add,overlap_transpose cut U h,ps chargeConj]
  refine ⟨?_,positive _ _ _ _ charge_ne g a s t k grade.1 grade.2 p,
    square _ _ _ _ charge_ne g a s t k⟩
  rw [transpose_mul,charge_transpose,mul_neg,k]

end
end Paper.Majorana
