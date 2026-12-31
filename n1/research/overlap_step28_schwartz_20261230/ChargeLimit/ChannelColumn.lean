import ChargeLimit.ChannelColor

/-! A column contraction rule along every Pauli arc, including variation of the other slots. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Channel.Color
variable {i j k a b c : C}

def col (M : Rep) (a : C) (f : C → ℂ) : ℂ := ∑ i, M i a * f i

lemma col_one (a : C) (f : C → ℂ) : col 1 a f = f a := by
  simp [col,Matrix.one_apply,ite_mul]

def colMap (a : C) (f : C → ℂ) : Rep →ₗ[ℂ] ℂ where
  toFun M := col M a f
  map_add' M N := by simp [col,add_mul,Finset.sum_add_distrib]
  map_smul' r M := by simp [col,Finset.mul_sum,mul_assoc]

lemma col_plane (i j a : C) (f : C → ℂ) :
    col (plane i j) a f =
      (if j = a then f i else 0) - (if i = a then f j else 0) := by
  simp [col,plane,Matrix.single_apply,sub_mul,Finset.sum_sub_distrib,
    ite_mul,ite_and]

lemma slope (p a : C) {f : C → ℝ → ℂ} {g : C → ℂ}
    (h : ∀ i, HasDerivAt (f i) (g i) 0) :
    HasDerivAt (fun t => col (Paper.adjoint (arc p t)) a (fun i => f i t))
      (col (gen p) a (fun i => f i 0) + g a) 0 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (differentiated p i a).mul (h i)
  simp only [Finset.sum_add_distrib,arc_zero,adjoint_one] at hd
  rw [← col_one a g]
  exact hd

lemma third (a b : C) : ∃ d : C, d ≠ a ∧ d ≠ b := by
  revert a b
  decide

end ChargeLimit.Channel.Color
