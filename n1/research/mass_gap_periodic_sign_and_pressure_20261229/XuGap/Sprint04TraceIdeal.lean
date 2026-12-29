import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-! Finite-dimensional trace duality estimates in the complex site metric.
The test operator is arbitrary and the norm is the Hilbert operator norm. -/

noncomputable section
open scoped InnerProductSpace InnerProduct
open ContinuousLinearMap

namespace XuGap.Sprint04

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι]

def tr (A : Op E) : ℂ := LinearMap.trace ℂ E A.toLinearMap

/-- The second component is the finite-dimensional dual trace-norm bound. -/
structure TraceBound (A : Op E) (r : ℝ) : Prop where
  op : ‖A‖ ≤ r
  test : ∀ T : Op E, ‖tr (A * T)‖ ≤ r * ‖T‖

theorem TraceBound.add {A B : Op E} {r s : ℝ} (ha : TraceBound A r) (hb : TraceBound B s) :
    TraceBound (A + B) (r + s) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add ha.op hb.op), fun T => ?_⟩
  rw [add_mul, add_mul, tr]
  change ‖LinearMap.trace ℂ E ((A*T).toLinearMap + (B*T).toLinearMap)‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (ha.test T) (hb.test T))

variable (b : OrthonormalBasis ι ℂ E)

def hs (A : Op E) : ℝ := Real.sqrt (∑ i, ‖A (b i)‖ ^ 2)

theorem hs_nonneg (A : Op E) : 0 ≤ hs b A := Real.sqrt_nonneg _

theorem hs_adjoint [CompleteSpace E] (A : Op E) : hs b (A†) = hs b A := by
  unfold hs
  congr 1
  calc
    _ = ∑ i, ∑ j, ‖⟪b j, (A†) (b i)⟫_ℂ‖ ^ 2 := by
      simp_rw [b.sum_sq_norm_inner]
    _ = ∑ j, ∑ i, ‖⟪b i, A (b j)⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
    _ = _ := by simp_rw [b.sum_sq_norm_inner]

theorem op_le_hs (A : Op E) : ‖A‖ ≤ hs b A := by
  refine A.opNorm_le_bound (hs_nonneg b A) fun x => ?_
  calc
    ‖A x‖ = ‖∑ i, ⟪b i, x⟫_ℂ • A (b i)‖ := by
      simpa only [map_sum, map_smul] using (congrArg (fun y => ‖A y‖) (b.sum_repr' x)).symm
    _ ≤ ∑ i, ‖A (b i)‖ * ‖⟪b i, x⟫_ℂ‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun i _ => by rw [norm_smul, mul_comm]
    _ ≤ _ := by
      simpa only [b.sum_sq_norm_inner, Real.sqrt_sq (norm_nonneg x), hs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖A (b i)‖)
          (fun i => ‖⟪b i, x⟫_ℂ‖)

theorem hs_mul_left (A B : Op E) : hs b (A * B) ≤ ‖A‖ * hs b B := by
  unfold hs
  calc
    _ ≤ Real.sqrt (∑ i, (‖A‖ * ‖B (b i)‖) ^ 2) := by
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (B (b i))) 2)
    _ = _ := by
      simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]

theorem hs_mul_right [CompleteSpace E] (A B : Op E) : hs b (A * B) ≤ hs b A * ‖B‖ := by
  rw [← hs_adjoint b (A * B), show (A * B)† = B† * A† from adjoint_comp A B, mul_comm]
  simpa only [hs_adjoint, LinearIsometryEquiv.norm_map] using hs_mul_left b (B†) (A†)

theorem tr_in_basis (A : Op E) : tr A = ∑ i, ⟪b i, A (b i)⟫_ℂ := by
  classical
  rw [tr, LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, b.repr_apply_apply]

variable [CompleteSpace E]

theorem tr_mul_le (A B : Op E) : ‖tr (A * B)‖ ≤ hs b A * hs b B := by
  rw [tr_in_basis b, ← hs_adjoint b A]
  calc
    _ ≤ ∑ i, ‖(A†) (b i)‖ * ‖B (b i)‖ := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_apply, ← adjoint_inner_left]
      exact norm_inner_le_norm _ _
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖(A†) (b i)‖)
      (fun i => ‖B (b i)‖)

theorem trace_sandwich {L M R : Op E} {l m r : ℝ}
    (hl : hs b L ≤ l) (hm : ‖M‖ ≤ m) (hr : hs b R ≤ r) :
    TraceBound (L * M * R) (l * m * r) := by
  have hl0 := (hs_nonneg b L).trans hl
  have hm0 := (norm_nonneg M).trans hm
  have hLM := (hs_mul_right b L M).trans
    (mul_le_mul hl hm (norm_nonneg _) hl0)
  have hLM0 := mul_nonneg hl0 hm0
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul ((op_le_hs b _).trans hLM)
      ((op_le_hs b _).trans hr) (norm_nonneg _) hLM0)
  · intro T
    rw [mul_assoc (L * M) R T, mul_assoc (l * m) r]
    exact (tr_mul_le b _ _).trans (mul_le_mul hLM
      ((hs_mul_right b R T).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
      (hs_nonneg b _) hLM0)

end XuGap.Sprint04

#print axioms XuGap.Sprint04.TraceBound.add
#print axioms XuGap.Sprint04.hs_nonneg
#print axioms XuGap.Sprint04.hs_adjoint
#print axioms XuGap.Sprint04.op_le_hs
#print axioms XuGap.Sprint04.hs_mul_left
#print axioms XuGap.Sprint04.hs_mul_right
#print axioms XuGap.Sprint04.tr_in_basis
#print axioms XuGap.Sprint04.tr_mul_le
#print axioms XuGap.Sprint04.trace_sandwich
