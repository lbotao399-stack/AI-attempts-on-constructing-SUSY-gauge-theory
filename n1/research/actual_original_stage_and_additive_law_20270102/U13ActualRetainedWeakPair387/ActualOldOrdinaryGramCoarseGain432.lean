import ActualOldOrdinaryGramL2Vector432
/-! The actual real coarse two-spin Clifford graph has
X Y = r·1 and Y=X†. Its empty-mode receiver (1+XY)^−1,
also with X at its input and Y at its output, is uniformly
contractive. This is the pole-safe gain for the actual
augmented solve, without dividing by the coarse momentum. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryGramCoarseCliffordNorm432(X Y:Matrix (Fin 2) (Fin 2) ℂ)
    (r:ℝ)(hr:0≤r)(hY:Y=Xᴴ)(hXY:X*Y=(r:ℂ)•1):
    ‖X‖=‖Y‖ ∧ ‖Y‖^2=r:=by
  have hn:‖Y‖=‖X‖:=by rw [hY,Matrix.l2_opNorm_conjTranspose]
  refine ⟨hn.symm,?_⟩
  have hstar:Yᴴ=X:=by rw [hY,Matrix.conjTranspose_conjTranspose]
  rw [pow_two,←Matrix.l2_opNorm_conjTranspose_mul_self,hstar,hXY,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_one,mul_one]

theorem actualOldOrdinaryGramCoarseInverseScalar432(X Y:Matrix (Fin 2) (Fin 2) ℂ)
    (r:ℝ)(hr:0≤r)(hXY:X*Y=(r:ℂ)•1)(hUnit:IsUnit (1+X*Y).det):
    (1+X*Y)⁻¹=((1+(r:ℂ))⁻¹)•1:=by
  have hR:(1+(r:ℂ))≠0:=by exact_mod_cast (show 1+r≠0 by positivity)
  have hW:1+X*Y=(1+(r:ℂ))•1:=by rw [hXY,add_smul,one_smul]
  have hI:(1+X*Y)*(((1+(r:ℂ))⁻¹)•(1:Matrix (Fin 2) (Fin 2) ℂ))=1:=by
    rw [hW,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.one_mul,mul_inv_cancel₀ hR,one_smul]
  calc
    _=(1+X*Y)⁻¹*((1+X*Y)*(((1+(r:ℂ))⁻¹)•(1:Matrix (Fin 2) (Fin 2) ℂ))):=by rw [hI,Matrix.mul_one]
    _=_:=by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hUnit,Matrix.one_mul]

theorem actualOldOrdinaryGramCoarseGain432(X Y:Matrix (Fin 2) (Fin 2) ℂ)
    (r:ℝ)(hr:0≤r)(hY:Y=Xᴴ)(hXY:X*Y=(r:ℂ)•1)(hUnit:IsUnit (1+X*Y).det)
    (f:Fin 2→ℂ):
    let W:=(1+X*Y)⁻¹
    actualOldOrdinaryGramL2Vec432 (W*ᵥ f)≤actualOldOrdinaryGramL2Vec432 f ∧
    actualOldOrdinaryGramL2Vec432 (Y*ᵥ (W*ᵥ f))≤actualOldOrdinaryGramL2Vec432 f ∧
    actualOldOrdinaryGramL2Vec432 (W*ᵥ (X*ᵥ f))≤actualOldOrdinaryGramL2Vec432 f ∧
    actualOldOrdinaryGramL2Vec432 (Y*ᵥ (W*ᵥ (X*ᵥ f)))≤actualOldOrdinaryGramL2Vec432 f:=by
  let W:=(1+X*Y)⁻¹
  have hp:=actualOldOrdinaryGramCoarseCliffordNorm432 X Y r hr hY hXY
  have hW:‖W‖=1/(1+r):=by
    dsimp [W]
    rw [actualOldOrdinaryGramCoarseInverseScalar432 X Y r hr hXY hUnit,norm_smul,norm_one,mul_one,norm_inv]
    have hnorm:‖(1+(r:ℂ))‖=1+r:=by rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [hnorm,one_div]
  have hDen:0<1+r:=by positivity
  have hX:‖X‖≤1+r:=by
    rw [hp.1]
    nlinarith [sq_nonneg (‖Y‖-1/2),hp.2]
  have hY':‖Y‖≤1+r:=hp.1 ▸ hX
  have hWX:‖W‖*‖X‖≤1:=by rw [hW,one_div_mul_eq_div];exact (div_le_one hDen).2 hX
  have hYW:‖Y‖*‖W‖≤1:=by rw [mul_comm,hW,one_div_mul_eq_div];exact (div_le_one hDen).2 hY'
  have hW₁:‖W‖≤1:=by rw [hW];exact (div_le_one hDen).2 (by linarith)
  have hYWX:‖Y‖*‖W‖*‖X‖≤1:=by
    rw [hW,hp.1]
    have he:‖Y‖*(1/(1+r))*‖Y‖=r/(1+r):=by field_simp [hDen.ne'];nlinarith [hp.2]
    rw [he];exact (div_le_one hDen).2 (by linarith)
  have h0:=actualOldOrdinaryGramL2VecNonneg432 f
  have hf:=actualOldOrdinaryGramL2MulVec432 W f
  have hx:=actualOldOrdinaryGramL2MulVec432 X f
  have hy:=actualOldOrdinaryGramL2MulVec432 Y (W*ᵥ f)
  have hfx:=actualOldOrdinaryGramL2MulVec432 W (X*ᵥ f)
  have hyx:=actualOldOrdinaryGramL2MulVec432 Y (W*ᵥ (X*ᵥ f))
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨hf.trans (mul_le_of_le_one_left h0 hW₁),?_,?_,?_⟩
  · calc
      _≤‖Y‖*(‖W‖*actualOldOrdinaryGramL2Vec432 f):=hy.trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
      _=(‖Y‖*‖W‖)*actualOldOrdinaryGramL2Vec432 f:=by ring
      _≤_:=mul_le_of_le_one_left h0 hYW
  · calc
      _≤‖W‖*(‖X‖*actualOldOrdinaryGramL2Vec432 f):=hfx.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      _=(‖W‖*‖X‖)*actualOldOrdinaryGramL2Vec432 f:=by ring
      _≤_:=mul_le_of_le_one_left h0 hWX
  · calc
      _≤‖Y‖*(‖W‖*(‖X‖*actualOldOrdinaryGramL2Vec432 f)):=hyx.trans
        (mul_le_mul_of_nonneg_left (hfx.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _))
      _=(‖Y‖*‖W‖*‖X‖)*actualOldOrdinaryGramL2Vec432 f:=by ring
      _≤_:=mul_le_of_le_one_left h0 hYWX
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCoarseCliffordNorm432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCoarseInverseScalar432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramCoarseGain432
