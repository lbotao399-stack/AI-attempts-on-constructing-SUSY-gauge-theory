import ChargeLimit.ComplexBoost

/-! The 66 actual labels have an entire rapidity matrix. At either
quarter turn every row has just one nonzero entry of modulus one,
with the same permutation for both turns. -/
noncomputable section
open Paper Complex Matrix
namespace ChargeLimit.Wedge
open Physical

def spinWeight (t : ℂ) (i : Fin 4) : ℂ :=
  if i = 0 ∨ i = 3 then exp (-(t/2)) else exp (t/2)

def spinEntry (t : ℂ) (i j : Fin 4) : ℂ := if i = j then spinWeight t i else 0

lemma spin_real (t : ℝ) (i j : Fin 4) :
    spinEntry t i j = spinor (boost t)⁻¹ i j := by
  rw [spinor,inv_inv,← boost_neg,boost_diag,boost_diag,neg_div,neg_neg]
  have he : !![(Real.exp (t/2):ℂ),0;0,(Real.exp (-(t/2)):ℂ)]ᴴ =
      !![(Real.exp (t/2):ℂ),0;0,(Real.exp (-(t/2)):ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_exp]
  rw [he,ofReal_exp,ofReal_exp,ofReal_neg,ofReal_div,ofReal_ofNat]
  fin_cases i <;> fin_cases j <;> rfl

def label (t : ℂ) : Paper.Field → Paper.Field → ℂ
  | .bilinear u, .bilinear v => if u = v then 1 else 0
  | .strength ρ σ α, .strength ρ' σ' β =>
    tensor t ρ' ρ * tensor t σ' σ * spinEntry t α β
  | _, _ => 0

lemma label_real (t : ℝ) (l m : Paper.Field) :
    label t l m = covariance (boost t) l m := by
  cases l <;> cases m <;> simp only [label,covariance,tensor_real,spin_real]

lemma label_analytic (l m : Paper.Field) : Differentiable ℂ fun t => label t l m := by
  cases l <;> cases m
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _
  simp only [label]
  apply ((tensor_analytic _ _).mul (tensor_analytic _ _)).mul
  unfold spinEntry spinWeight
  split_ifs <;> fun_prop

def reflect : Paper.Field → Paper.Field
  | .bilinear u => .bilinear u
  | .strength ρ σ α => .strength (swap ρ) (swap σ) α

lemma involution (l : Paper.Field) : reflect (reflect l) = l := by
  cases l <;> simp [reflect,swap]

def unit (b : Bool) : Paper.Field → ℂ
  | .bilinear _ => 1
  | .strength ρ σ α => phase b ρ * phase b σ * spinWeight (quarter b) α

lemma unit_norm (b : Bool) (l : Paper.Field) : ‖unit b l‖ = 1 := by
  cases l with
  | bilinear => exact norm_one
  | strength ρ σ α =>
    rw [unit,norm_mul,norm_mul,phase_norm,phase_norm]
    unfold spinWeight
    split <;> simp [Complex.norm_exp,quarter,div_ofNat_re]

lemma label_quarter (b : Bool) (l m : Paper.Field) :
    label (quarter b) l m = if m = reflect l then unit b l else 0 := by
  cases l <;> cases m <;> simp only [label,reflect,unit,tensor_quarter,spinEntry,
    Paper.Field.bilinear.injEq,Paper.Field.strength.injEq,reduceCtorEq,if_false]
  · simp [eq_comm]
  split_ifs <;> simp_all

end ChargeLimit.Wedge
