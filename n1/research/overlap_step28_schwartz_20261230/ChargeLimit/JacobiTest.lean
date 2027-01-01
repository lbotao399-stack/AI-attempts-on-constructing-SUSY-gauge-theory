import ChargeLimit.JacobiBasis
import ChargeLimit.MinorCover

/-! The relative Hadamard bound for general priced insertions. The
reference value is the original vacuum and the price reflects its spectral gap. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Jacobi
open Minor
variable {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ} {l : List n}

variable {G R : FieldOp N} {b : ℝ}

theorem hadamard (ht : 0 < t) (hl : t ≤ 1)
    (ha : Gᵀ = -G) (h : ‖G‖ ≤ 1) (hb : 0 ≤ b) (hg : ‖G.det‖ ≤ b^2)
    (hr : ‖R‖ ≤ 1) (e : G * R = (↑(t^2:ℝ):ℂ) • (1 : FieldOp N))
    {k : ℕ} (v : Fin k → Minor.Vector N) :
    t^k * ‖value G (List.ofFn fun i => field N (v i)).prod‖ ≤ b * ∏ i, ‖v i‖ := by
  let f (n : ℕ) := if hn : n < k then v ⟨n,hn⟩ else 0
  have hf (i : Fin k) : f i.val = v i := dif_pos i.isLt
  obtain ⟨l,z,_,hk,hz,he⟩ := normal_form f k
  simp only [initial,hf] at he hz
  rw [he,value_smul,norm_mul,mul_comm ‖z‖,← mul_assoc]
  have ht' := pow_le_pow_of_le_one ht.le hl hk
  exact mul_le_mul ((mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans
    (blade_bound ha h hb hg hr e (basis f) l)) hz (norm_nonneg _) hb

theorem test (ht : 0 < t) (hl : t ≤ 1)
    (ha : Gᵀ = -G) (h : ‖G‖ ≤ 1) (hb : 0 ≤ b) (hg : ‖G.det‖ ≤ b^2)
    (hr : ‖R‖ ≤ 1) (e : G * R = (↑(t^2:ℝ):ℂ) • (1 : FieldOp N)) :
    Tested G t⁻¹ 1 b := by
  refine ⟨(inv_pos.mpr ht).le,hb,fun v => ?_⟩
  rw [one_mul]
  have hv := hadamard ht hl ha h hb hg hr e v.get
  rw [← List.ofFn_get v,List.map_ofFn,List.map_ofFn,Fin.prod_ofFn]
  simp only [Function.comp_apply]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow,
    mul_left_comm,le_inv_mul_iff₀ (pow_pos ht _)]
  exact hv

end ChargeLimit.Jacobi
