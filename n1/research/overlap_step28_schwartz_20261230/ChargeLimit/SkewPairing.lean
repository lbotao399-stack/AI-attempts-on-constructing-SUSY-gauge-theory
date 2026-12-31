import ChargeLimit.SkewDecompose

/-! Every complex alternating matrix of even size is a pullback of
the precise pairing used by the article's Pfaffian. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Skew
variable {n ι : Type}

def pack (e : ι × Bool ≃ n) (u v : ι → n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i => if (e.symm i).2 then v (e.symm i).1 else u (e.symm i).1

lemma pack_apply (e : ι × Bool ≃ n) (u v : ι → n → ℂ) (t : ι) (b : Bool) (j : n) :
    pack e u v (e (t,b)) j = if b then v t j else u t j := by
  cases b <;> simp [pack]

variable [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

lemma pair_pack (e : ι × Bool ≃ n) (u v : ι → n → ℂ) (t : ι) (b : Bool) (j : n) :
    (pairing e * pack e u v) (e (t,b)) j = if b then -u t j else v t j := by
  rw [Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · cases b <;> simp [pairing_apply,pack_apply]
  · intro r _ hr
    simp [pairing_apply,Ne.symm hr]
  exact fun h => (h (Finset.mem_univ t)).elim

lemma pack_product (e : ι × Bool ≃ n) (u v : ι → n → ℂ) (i j : n) :
    ((pack e u v)ᵀ * pairing e * pack e u v) i j = ∑ t, wedge (u t) (v t) i j := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [pack_apply,pair_pack,wedge]
  ring

theorem congruence (e : ι × Bool ≃ n) {A : Matrix n n ℂ} (ha : Aᵀ = -A) :
    ∃ B : Matrix n n ℂ, A = Bᵀ * pairing e * B := by
  have hc : Fintype.card n = 2 * Fintype.card ι := by
    rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool,mul_comm]
  obtain ⟨u,v,h⟩ := decompose ha hc.le
  exact ⟨pack e u v,Matrix.ext fun i j => (h i j).trans (pack_product e u v i j).symm⟩

end ChargeLimit.Skew
