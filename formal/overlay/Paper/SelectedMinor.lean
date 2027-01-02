import Paper.Propagator

/-! # The selected coefficient squared as a principal minor

First take the determinant without dividing by the vacuum. Only
the second equality, reducing to the inverse, requires a unit. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

lemma grading (s : Finset (Pair N)) :
    onSpin gammaFive * mask (pairs N) s=mask (pairs N) s * onSpin gammaFive := by
  ext ⟨x,i,a⟩ ⟨y,j,b⟩
  rw [mask,mul_diagonal,diagonal_mul]
  by_cases u : x=y
  · subst y
    by_cases v : a=b
    · subst b
      by_cases l : i=j
      · subst j; rw [mul_comm]
      fin_cases i <;> fin_cases j <;> first | exact False.elim (l rfl) | simp [onSpin,gammaFive]
    simp [onSpin,Matrix.one_apply_ne v]
  simp [onSpin,u]

theorem coefficient_square (cut : Lattice N) (V : GaugeField N)
    (r : Regular V) (s : Finset (Pair N)) :
    coefficient cut V s ^ 2 = det (overlap cut V - mask (pairs N) s) := by
  let D := overlap cut V
  let P := mask (pairs N) s
  let G := onSpin (N:=N) gammaFive
  have a : IsSelfAdjoint G := five_hermitian
  have h : IsSelfAdjoint (G*D) := by
    have e : G*D=G-chiralGenerator cut V := by
      unfold D G; rw [chiralGenerator,mul_sub,mul_one,sub_sub_cancel]
    rw [e]
    exact a.sub (generator_hermitian cut V r)
  have hp : IsSelfAdjoint P := by
    apply isHermitian_diagonal_of_self_adjoint
    funext i
    simp
  have gp : IsSelfAdjoint (G*P) := by
    rw [IsSelfAdjoint,star_mul,hp,a]
    exact (grading s).symm
  have t : Pᵀ * onSpin chargeConj = onSpin chargeConj * P := by
    unfold P
    rw [charge_pairing,mask_eq,transpose_smul,transpose_sub,transpose_one,symmetric,
      smul_mul_assoc,sub_mul,one_mul,mul_smul_comm,mul_sub,mul_one,preserves]
  have e : coefficient cut V s = (-1:ℂ)^s.card *
      (berezin (gaussian (onSpin chargeConj * (D-P)))/massIntegral N) := by
    change berezinOn (gaussianOn (onSpin chargeConj * D) * term (pairs N) s) / massIntegral N = _
    rw [term,← charge_pairing,mul_smul_comm,← Berezin.gaussian_add,← sub_eq_add_neg,
      ← Matrix.mul_sub,map_smul,smul_eq_mul,mul_div_assoc]
    rfl
  rw [e,Majorana.normalize,mul_pow,← pow_mul,mul_comm s.card,pow_mul,neg_sq,one_pow,one_pow,one_mul]
  exact Majorana.square _ _ G _ charge_ne (by unfold G; rw [spin_mul,five_sq,spin_one]) a
    (by unfold G; rw [spin_transpose,five_transpose,five_comm])
    (by rw [mul_sub]; exact h.sub gp)
    (by unfold D; rw [transpose_sub,sub_mul,overlap_transpose cut V r,t,mul_sub])

variable {n l : Type} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l]

def restrict (f : l → n) : Matrix l n ℂ := of fun i p => if f i=p then 1 else 0

omit [Fintype l] [DecidableEq l] in
lemma readback (D : Matrix n n ℂ) (f : l → n) :
    restrict f * D * (restrict f)ᵀ = D.submatrix f f := by
  ext i j
  simp [restrict,Matrix.mul_apply]

theorem selected (D : Matrix n n ℂ) (d : D.det ≠ 0) (f : l → n) (i : Function.Injective f) :
    det (D-(restrict f)ᵀ*restrict f) = det D * det ((1-D⁻¹).submatrix f f) := by
  have u := isUnit_iff_ne_zero.mpr d
  have q : D-(restrict f)ᵀ * restrict f = D * (1 - D⁻¹ * (restrict f)ᵀ * restrict f) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u,Matrix.one_mul]
  rw [q,det_mul,det_one_sub_mul_comm,← Matrix.mul_assoc]
  have a : (1-D⁻¹).submatrix f f=1-(D⁻¹).submatrix f f := by
    rw [submatrix_sub,Pi.sub_apply,Pi.sub_apply,submatrix_one _ i]
  rw [a,readback]

end
end Paper.PairFlip
