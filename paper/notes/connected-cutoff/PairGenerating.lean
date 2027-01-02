import PairParameters

/-! # The doubled kernel of independently weighted chiral pairs -/
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace Paper.Occupied
open Matrix ConnectedCutoff
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

def pairGenerating (s : Lattice N × Fin 3 × Bool → ℂ) : ℂ :=
  fiber cut U (gaussianOn (pairedSource (pairs N) s)) / sigmaConstant N

theorem pairGenerating_update (s : Lattice N × Fin 3 × Bool → ℂ)
    (p : Lattice N × Fin 3 × Bool) :
    ∃ a b : ℂ, ∀ z, pairGenerating cut U (Function.update s p z) = a + z*b := by
  let A := gaussianOn (pairedSource (pairs N) (Function.update s p 0))
  refine ⟨fiber cut U A / sigmaConstant N,
    fiber cut U (A * (gen (pairs N (p,false)) * gen (pairs N (p,true)))) / sigmaConstant N,
    fun z => ?_⟩
  rw [pairGenerating,pairedSource_gaussian,mul_add,mul_one,mul_smul_comm,map_add,
    map_smul,smul_eq_mul,add_div,mul_div_assoc]

theorem pairGenerating_zero :
    pairGenerating cut U 0 = fiber cut U 1 / sigmaConstant N := by
  have he : pairedSource (pairs N) 0 = 0 := by
    ext i j
    simp [pairedSource]
  rw [pairGenerating,he]
  change fiber cut U (grassExp (form 0)) / _ = _
  simp [form,grassExp,Finset.sum_range_succ',pow_succ]

theorem pairGenerating_kernel (s : Lattice N × Fin 3 × Bool → ℂ) :
    pairGenerating cut U s =
      berezinOn (gaussianOn (fromBlocks
        (onSpin chargeConj * (diagonal (fun i => s ((pairs N).symm i).1) - 1))
        (onSpin chargeConj) (onSpin chargeConj) (onSpin chargeConj * (overlap cut U-1)))) /
        sigmaConstant N := by
  let A := pairedSource (pairs N) s
  have ha : subst (first (n:=Component N)) (gaussianOn A) =
      gaussianOn (((first (n:=Component N))ᵀ * A : Matrix (Component N ⊕ Component N) (Component N) ℂ) * (first (n:=Component N))) := by
    change subst first (grassExp (form _)) = grassExp (form _)
    rw [exp_subst _ (form_body _)]
    exact congrArg grassExp (subst_form _ _)
  have hb : ((first (n:=Component N))ᵀ * A : Matrix (Component N ⊕ Component N) (Component N) ℂ) * (first (n:=Component N)) = fromBlocks A 0 0 (0 : FieldOp N) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [first,Matrix.mul_apply,fromCols,Matrix.one_apply]
  have he : -onSpin chargeConj + A =
      onSpin chargeConj * (diagonal (fun i => s ((pairs N).symm i).1) - 1) := by
    unfold A pairedSource
    rw [mul_sub,mul_one,charge_pairing,sub_eq_add_neg,add_comm]
  rw [pairGenerating,fiber_apply,ha,← gaussian_add,hb,kernel,fromBlocks_add,he,
    add_zero,add_zero]

private theorem source_zerodet {n : Type} [Fintype n] [dec : DecidableEq n]
    {A : Matrix n n ℂ} (hA : Aᵀ = -A) :
    berezinOn (gaussianOn A) = 0 ↔ A.det = 0 := by
  letI ord : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  have he : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  rw [← norm_eq_zero,← norm_eq_zero (a:=A.det),← berezin_det_norm hA,sq_eq_zero_iff]

theorem pairGenerating_zero_iff (h : Regular U) (s : Lattice N × Fin 3 × Bool → ℂ) :
    pairGenerating cut U s = 0 ↔
      (fromBlocks
        (onSpin chargeConj * (diagonal (fun i => s ((pairs N).symm i).1) - 1))
        (onSpin chargeConj) (onSpin chargeConj)
        (onSpin chargeConj * (overlap cut U-1))).det = 0 := by
  rw [pairGenerating_kernel,div_eq_zero_iff,or_iff_left sigmaConstant_ne]
  apply source_zerodet
  have he := pairedSource_skew (pairs N) s
  unfold pairedSource at he
  rw [← charge_pairing] at he
  rw [fromBlocks_transpose,fromBlocks_neg,mul_sub,mul_one,transpose_sub,he,
    charge_transpose,mul_sub,mul_one,transpose_sub,charge_overlap cut U h,charge_transpose,
    neg_sub,neg_sub,sub_neg_eq_add,sub_neg_eq_add,sub_eq_add_neg,sub_eq_add_neg,add_comm,
    add_comm (onSpin chargeConj)]
  rw [add_comm (-(onSpin chargeConj * overlap cut U))]

end
end Paper.Occupied
