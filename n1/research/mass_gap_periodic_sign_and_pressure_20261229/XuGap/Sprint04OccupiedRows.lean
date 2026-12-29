import XuGap.Sprint04TraceIdeal

/-!
The charged covariance is the oblique projection onto the occupied plane
along the kernel of the test projection. Expanding the difference in the
reverse direction avoids putting the unknown charged rows on the right.
-/
noncomputable section
open scoped InnerProduct
open ContinuousLinearMap

namespace XuGap.Sprint04
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι]

/-- For the physical operators W and F are orthogonal projections.
Only these absorption laws of Q = (F|W)⁻¹ F enter the comparison. -/
structure Transition (W F Q : Op E) : Prop where
  range : W * Q = Q
  fixes : Q * W = W
  reads : F * Q = F
  factors : Q * F = Q

theorem Transition.reverse {W F C V G D : Op E}
    (h : Transition W F C) (k : Transition V G D) :
    D - C = (1 - D) * (V - W) * C + D * (G - F) * (1 - C) := by
  have a : (1 - D) * (V - W) * C = D * C - C := by
    rw [mul_sub, sub_mul (1 : Op E) D V, one_mul, k.fixes, sub_self, zero_sub,
      neg_mul, mul_assoc, h.range, sub_mul, one_mul, neg_sub]
  have c : D * (G - F) * (1 - C) = D - D * C := by
    rw [mul_sub D, k.factors, sub_mul, mul_assoc D F, mul_sub F, mul_one, h.reads, sub_self,
      mul_zero, sub_zero, mul_sub, mul_one]
  rw [a, c, add_comm, sub_add_sub_cancel]

/-- With nested test spaces the other direction contains just one term. -/
theorem Transition.nested {W F C V G D : Op E}
    (h : Transition W F C) (k : Transition V G D) (hFG : F * G = F) :
    D - C = (1 - C) * (V - W) * D := by
  have hCG : C * G = C := by
    calc
      _ = C * F * G := by rw [h.factors]
      _ = C := by rw [mul_assoc, hFG, h.factors]
  have hCD : C * D = C := by
    calc
      _ = C * G * D := by rw [hCG]
      _ = C := by rw [mul_assoc, k.reads, hCG]
  rw [mul_sub, sub_mul (1 : Op E) C W, one_mul, h.fixes, sub_self, sub_zero,
    mul_assoc, k.range, sub_mul, one_mul, hCD]

variable (b : OrthonormalBasis ι ℂ E)

/-- Point columns, in the original unweighted orthonormal site basis. -/
def Columns (A : Op E) (r : ℝ) : Prop := ∀ i, ‖A (b i)‖ ≤ r

theorem columns_compl {A : Op E} {r : ℝ} (h : Columns b A r) :
    Columns b (1 - A) (1 + r) := by
  intro i
  rw [sub_apply, one_apply]
  exact (norm_sub_le _ _).trans (add_le_add (b.norm_eq_one i).le (h i))

/-- Multiplication by a site weight on the right only costs point columns. -/
theorem hs_weight {A U : Op E} {r : ℝ} (hr : 0 ≤ r)
    (ha : Columns b A r) (hu : ∀ i, ∃ t : ℂ, U (b i) = t • b i) :
    hs b (A * U) ≤ r * hs b U := by
  unfold hs
  calc
    _ ≤ Real.sqrt (∑ i, (r * ‖U (b i)‖)^2) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      obtain ⟨t, ht⟩ := hu i
      rw [mul_apply, ht, map_smul, norm_smul, norm_smul, b.norm_eq_one, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
    _ = _ := by
      simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr]

variable [CompleteSpace E]

/-- A two-sided local defect U M U. The size includes the entire squared
Hilbert–Schmidt mass of U. No positivity or rank bound on M is required. -/
def LocalDefect (D : Op E) (d : ℝ) : Prop :=
  ∃ U M : Op E, U† = U ∧ (∀ i, ∃ t : ℂ, U (b i) = t • b i) ∧
    D = U * M * U ∧ hs b U * ‖M‖ * hs b U ≤ d

theorem hs_left_weight {A U : Op E} {r : ℝ} (hr : 0 ≤ r)
    (ha : Columns b (A†) r) (hsym : U† = U)
    (hu : ∀ i, ∃ t : ℂ, U (b i) = t • b i) :
    hs b (U * A) ≤ r * hs b U := by
  rw [← hs_adjoint, show (U * A)† = A† * U† from adjoint_comp U A, hsym]
  exact hs_weight b hr ha hu

theorem trace_local {L D R : Op E} {l d r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hc : Columns b L l) (hd : LocalDefect b D d) (hw : Columns b (R†) r) :
    TraceBound (L * D * R) (l * d * r) := by
  obtain ⟨U, M, hsym, hu, rfl, hsize⟩ := hd
  have h := trace_sandwich b (hs_weight b hl hc hu) (le_refl ‖M‖)
    (hs_left_weight b hr hw hsym hu)
  have hcost : l * hs b U * ‖M‖ * (r * hs b U) ≤ l * d * r := by
    calc
      _ = l * (hs b U * ‖M‖ * hs b U) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hl) hr
  rw [← mul_assoc L, ← mul_assoc L, mul_assoc _ U R]
  exact ⟨h.op.trans hcost, fun T =>
    (h.test T).trans (mul_le_mul_of_nonneg_right hcost (norm_nonneg _))⟩

/-- No charged row input. The two defects may have different anchors. -/
theorem charged_trace {W F C V G D : Op E} {a c d e : ℝ}
    (h : Transition W F C) (k : Transition V G D)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hD : Columns b D a) (hC : Columns b (C†) c)
    (hW : LocalDefect b (V - W) d) (hF : LocalDefect b (G - F) e) :
    TraceBound (D - C) ((1 + a) * d * c + a * e * (1 + c)) := by
  have hc' : Columns b ((1 - C)†) (1 + c) := by
    rw [map_sub, show (1 : Op E)† = 1 from star_one _]
    exact columns_compl b hC
  rw [h.reverse k]
  exact (trace_local b (by positivity) hc (columns_compl b hD) hW hC).add
    (trace_local b ha (by positivity) hD hF hc')

theorem charged_rows {C D : Op E} {c r : ℝ}
    (hC : Columns b (C†) c) (h : TraceBound (D - C) r) :
    Columns b (D†) (c + r) := by
  intro i
  calc
    _ = ‖(C†) (b i) + ((D - C)†) (b i)‖ := by rw [map_sub, sub_apply, add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hC i)
      ((((D - C)†).le_opNorm (b i)).trans (by
        rw [b.norm_eq_one, mul_one, LinearIsometryEquiv.norm_map]
        exact h.op)))

theorem charged_local_hs {C D U : Op E} {c r : ℝ} (hc : 0 ≤ c)
    (hC : Columns b (C†) c) (h : TraceBound (D - C) r)
    (hsym : U† = U) (hu : ∀ i, ∃ t : ℂ, U (b i) = t • b i) :
    hs b (U * D) ≤ (c + r) * hs b U :=
  hs_left_weight b (add_nonneg hc ((norm_nonneg _).trans h.op))
    (charged_rows b hC h) hsym hu

end XuGap.Sprint04

#print axioms XuGap.Sprint04.Transition.reverse
#print axioms XuGap.Sprint04.Transition.nested
#print axioms XuGap.Sprint04.columns_compl
#print axioms XuGap.Sprint04.hs_weight
#print axioms XuGap.Sprint04.hs_left_weight
#print axioms XuGap.Sprint04.trace_local
#print axioms XuGap.Sprint04.charged_trace
#print axioms XuGap.Sprint04.charged_rows
#print axioms XuGap.Sprint04.charged_local_hs
