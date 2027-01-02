import FieldBound
import Retuned

/-! # From bounds on ordered gluino words to the physical mixed columns

The constant for the empty word is used once. Each bilinear contributes
six quadratic terms and its scalar subtraction, and each strength field
contributes three linear terms. The Grassmann factors keep their order.
-/
namespace Paper.Occupied
open ConnectedCutoff
noncomputable section
variable {N : ℕ+} {r C : ℝ}

/-- One bound per field, before summing over the mixing matrix. -/
def minorFieldFactor (r : ℝ) : Field → ℝ
  | .bilinear _ => 6*r^2 + 6
  | .strength _ _ _ => 3*r

theorem minorFieldFactor_nonneg (hr : 0 ≤ r) (m : Field) :
    0 ≤ minorFieldFactor r m := by
  cases m <;> simp only [minorFieldFactor] <;> positivity

theorem minorFieldFactor_le (r : ℝ) (m : Field) :
    minorFieldFactor r m ≤ 6*r^2 + 6 := by
  cases m with
  | bilinear _ => exact le_rfl
  | strength _ _ _ =>
    rw [minorFieldFactor]
    nlinarith only [sq_nonneg (r - 1/4)]

variable (f : Grassmann N →ₗ[ℂ] ℂ)
    (hf : ∀ w : List (Component N), ‖f (word w)‖ ≤ r^w.length * C)

include hf in
theorem minor_field_word_bound (U : GaugeField (N*2)) (x : Lattice N)
    (m : Field) (w : List (Component N)) :
    ‖f (latticeField x U m * word w)‖ ≤
      r^w.length * (minorFieldFactor r m * C) := by
  cases m with
  | bilinear u =>
    let A := chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))
    have hp (p q : Component N) :
        ‖f (gluino p * gluino q * word w)‖ ≤ r^(w.length+2) * C := by
      rw [mul_assoc]
      exact hf (p :: q :: w)
    have hs : (∑ α, ∑ β, ∑ _a : Fin 3, ‖A α β‖ * (r^(w.length+2) * C)) =
        6 * (r^(w.length+2) * C) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.sum_mul,← Finset.mul_sum]
      rw [show (∑ α, ∑ β, ‖A α β‖) = 2 from chiral_sum u]
      push_cast
      ring
    simp only [latticeField,sub_mul,Finset.sum_mul,smul_mul_assoc,one_mul,
      map_sub,map_sum,map_smul,map_nsmul]
    refine (norm_sub_le _ _).trans ?_
    rw [RCLike.norm_nsmul ℂ]
    refine (add_le_add (b := 6 * (r^(w.length+2) * C)) ?_
      (nsmul_le_nsmul_right (hf w) 6)).trans ?_
    · rw [← hs]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hp _ _) (norm_nonneg _)
    · rw [minorFieldFactor,nsmul_eq_mul,pow_add]
      push_cast
      exact le_of_eq (by ring)
  | strength ρ σ α =>
    simp only [latticeField,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a : Fin 3, r^(w.length+1) * C := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (fieldStrength_bound U x ρ σ a)).trans
          (hf ((x,α,a) :: w))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          minorFieldFactor,pow_succ]
        push_cast
        ring

include hf in
theorem minor_mixed_word_bound (U : GaugeField (N*2)) (x : Lattice N)
    (l : Field) (Z : Matrix Field Field ℂ) (w : List (Component N)) :
    ‖f ((∑ m, Z l m • latticeField x U m) * word w)‖ ≤
      r^w.length * ((∑ m, ‖Z l m‖ * minorFieldFactor r m) * C) := by
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (minor_field_word_bound f hf U x m w)
    (norm_nonneg (Z l m))).trans_eq (by ring)

include hf in
theorem minor_column_weighted (U : GaugeField (N*2)) {k : ℕ}
    (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖f (column x l Z U)‖ ≤
      (∏ i, ∑ m, ‖Z (l i) m‖ * minorFieldFactor r m) * C := by
  induction k generalizing f C with
  | zero => simpa [column,word] using hf []
  | succ k ih =>
    let A := ∑ m, Z (l 0) m • latticeField (x 0) U m
    let B := ∑ m, ‖Z (l 0) m‖ * minorFieldFactor r m
    have he := ih (C:=B*C) (f ∘ₗ LinearMap.mulLeft ℂ A)
      (minor_mixed_word_bound f hf U (x 0) (l 0) Z)
      (fun i => x i.succ) (fun i => l i.succ)
    rw [column,List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact he.trans_eq (by unfold B; ring)

include hf in
theorem minor_column_bound (hr : 1 ≤ r) (hC : 0 ≤ C) (U : GaugeField (N*2))
    {k : ℕ} (x : Fin k → Lattice N) (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖f (column x l Z U)‖ ≤
      (∏ i, ((6*r^2 + 6) * ∑ m, ‖Z (l i) m‖)) * C := by
  refine (minor_column_weighted f hf U x l Z).trans (mul_le_mul_of_nonneg_right ?_ hC)
  refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (norm_nonneg _) (minorFieldFactor_nonneg (zero_le_one.trans hr) m)) ?_
  intro i _
  rw [mul_comm,Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left (minorFieldFactor_le r m) (norm_nonneg _)

end
end Paper.Occupied
