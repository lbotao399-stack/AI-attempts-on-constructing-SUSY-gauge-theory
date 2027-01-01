import ChargeLimit.Bulk.Permute

/-! Uniform color-block control forward and backward at complex amplitude, including the antiperiodic signs. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Matrix
open VectorLoop.FiniteDet (slot)
open VectorLoop.WindowBound (slot_bound)
open ComplexLink (Patch block)
open Chart.Coordinates (vector vector_bound)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ}
  {P : Patch} {u r : ℝ} {F G H : FieldOp N}

lemma block_norm (cut : Lattice N) (k : Fin 4) (h : ‖A‖ * ‖z‖ < P.radius)
    (x : Lattice N) (i j : Fin 3) :
    ‖block cut k A z x i j‖ ≤ P.K * (‖A‖ * ‖z‖) := by
  rw [block,Matrix.smul_apply,norm_smul,ComplexLink.mark_norm,one_mul]
  have hh := mul_le_mul_of_nonneg_right (vector_bound A (x,k)) (norm_nonneg z)
  exact (P.scale (hh.trans_lt h) _ _).trans (mul_le_mul_of_nonneg_left hh P.pos.le)

lemma hopping (cut : Lattice N) (k : Fin 4) (h : ‖A‖ * ‖z‖ < P.radius) :
    ‖ComplexLink.forward cut k A z‖ ≤ 144 * (P.K * (‖A‖ * ‖z‖)) ∧
    ‖ComplexLink.backward cut k A z‖ ≤ 144 * (P.K * (‖A‖ * ‖z‖)) := by
  have hp := P.pos
  have hs : 0 ≤ P.K * (‖A‖ * ‖z‖) := by positivity
  refine ⟨place_norm (ComplexLink.shift N k) hs (block_norm cut k h),?_⟩
  rw [ComplexLink.backward_eq]
  exact place_norm (ComplexLink.shift N k).symm hs (fun _ i j => block_norm cut k h _ j i)

lemma spin_norm (k : Fin 4) (hf : ‖F‖ ≤ r) (hg : ‖G‖ ≤ r) :
    ‖ComplexLink.spin k F G‖ ≤ 2*r := by
  rw [ComplexLink.spin]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_mul_le _ _)).trans ?_)
  rw [norm_neg,norm_smul,norm_smul,CStarRing.norm_of_mem_unitary (Tail.gamma_unit N k),
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith [norm_add_le F G,norm_sub_le F G]

end ChargeLimit.Bulk
