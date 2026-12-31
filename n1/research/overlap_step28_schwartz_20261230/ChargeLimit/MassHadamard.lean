import ChargeLimit.MassBasis

/-! Any list of complex linear insertions with a cost of 1/t per
vector, retaining the fourth root of the comparison determinant. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact
variable {t b : ℝ} {A : FieldOp N}

theorem hadamard (ht : 0 < t) (hl : t ≤ 1) (hb : 0 ≤ b)
    (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) (hw : weight (t^2) A ≤ b^4)
    {k : ℕ} (v : Fin k → Minor.Vector N) :
    t^k * ‖value A (List.ofFn fun i => field N (v i)).prod‖ ≤ b * ∏ i, ‖v i‖ := by
  let f (n : ℕ) := if hn : n < k then v ⟨n,hn⟩ else 0
  have hf (i : Fin k) : f i.val = v i := dif_pos i.isLt
  obtain ⟨l,z,_,hk,hz,he⟩ := normal_form f k
  simp only [initial,hf] at he hz
  rw [he,value_smul,norm_mul,mul_comm ‖z‖,← mul_assoc]
  have ht' := pow_le_pow_of_le_one ht.le hl hk
  exact mul_le_mul ((mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans
    (blade_bound ht hl hb ha h hw (basis f) l)) hz (norm_nonneg _) hb

theorem products (ht : 0 < t) (hl : t ≤ 1) (hb : 0 ≤ b)
    (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) (hw : weight (t^2) A ≤ b^4)
    (v : List (Minor.Vector N)) :
    ‖value A (v.map (field N)).prod‖ ≤ b * (v.map (fun x => t⁻¹ * ‖x‖)).prod := by
  have hv := hadamard ht hl hb ha h hw v.get
  rw [← List.ofFn_get v,List.map_ofFn,List.map_ofFn,Fin.prod_ofFn]
  simp only [Function.comp_apply]
  rw [Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow,mul_left_comm,
    le_inv_mul_iff₀ (pow_pos ht _)]
  exact hv

end ChargeLimit.MassBound
