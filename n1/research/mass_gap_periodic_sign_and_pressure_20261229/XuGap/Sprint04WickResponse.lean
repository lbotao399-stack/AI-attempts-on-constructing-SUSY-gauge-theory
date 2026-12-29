import XuGap.Sprint04Pressure
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact finite signed Wick sums. Indices of edges are occurrences,
so coincident slots do not merge. No inverse of a covariance is used. -/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap Set
namespace XuGap.Sprint04

variable {E ι α κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] (b : OrthonormalBasis ι ℂ E)

def traceRead (A : Op E) : Op E →ₗ[ℂ] ℂ where
  toFun T := tr (A * T)
  map_add' T U := by
    rw [mul_add]
    exact map_add (LinearMap.trace ℂ E) (A * T).toLinearMap (A * U).toLinearMap
  map_smul' z T := by
    rw [mul_smul_comm]
    exact map_smul (LinearMap.trace ℂ E) z (A * T).toLinearMap

/-- The transpose of the indicated matrix unit, with no conjugation
of the coefficient multiplying it. -/
def edgeTest (i j : ι) : Op E := (innerSL ℂ (b i)).smulRight (b j)

theorem traceRead_edge (A : Op E) (i j : ι) :
    traceRead A (edgeTest b i j) = ⟪b i, A (b j)⟫_ℂ := by
  classical
  change tr (A * edgeTest b i j) = _
  rw [tr_in_basis b, Finset.sum_eq_single i]
  · simp [mul_apply, edgeTest, orthonormal_iff_ite.mp b.orthonormal]
  · intro k _ h
    simp [mul_apply, edgeTest, b.orthonormal.inner_eq_zero (Ne.symm h)]
  · simp

/-- A finite list of signed products after full normal ordering and
determinant expansion. The coefficient includes the permutation sign.
Distinct occurrences can use the same entry. -/
structure WickTable (ι α κ : Type*) where
  terms : Finset α
  edges : α → Finset κ
  row : α → κ → ι
  col : α → κ → ι
  coeff : α → ℝ → ℂ
  smooth : ∀ a ∈ terms, Differentiable ℝ (coeff a)

variable (T : WickTable ι α κ) (C D : Op E)

def entry (a : α) (k : κ) (x : ℝ) : ℂ :=
  ⟪b (T.row a k), C (b (T.col a k))⟫_ℂ +
    (x : ℂ) * ⟪b (T.row a k), (D - C) (b (T.col a k))⟫_ℂ

theorem entry_endpoints (a : α) (k : κ) :
    entry b T C D a k 0 = ⟪b (T.row a k), C (b (T.col a k))⟫_ℂ ∧
    entry b T C D a k 1 = ⟪b (T.row a k), D (b (T.col a k))⟫_ℂ := by
  simp [entry, inner_sub_right]

def wick (x : ℝ) : ℂ :=
  ∑ a ∈ T.terms, T.coeff a x * ∏ k ∈ T.edges a, entry b T C D a k x

def insertion (x : ℝ) : ℂ :=
  ∑ a ∈ T.terms, deriv (T.coeff a) x * ∏ k ∈ T.edges a, entry b T C D a k x

variable [DecidableEq κ]

def twoLeg (x : ℝ) : Op E :=
  ∑ a ∈ T.terms, T.coeff a x •
    ∑ k ∈ T.edges a, (∏ j ∈ (T.edges a).erase k, entry b T C D a j x) •
      edgeTest b (T.row a k) (T.col a k)

theorem wick_deriv (x : ℝ) :
    HasDerivAt (wick b T C D)
      (insertion b T C D x + traceRead (D - C) (twoLeg b T C D x)) x := by
  have de (a : α) (k : κ) : HasDerivAt (entry b T C D a k)
      ⟪b (T.row a k), (D - C) (b (T.col a k))⟫_ℂ x := by
    simpa only [entry, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id' x).ofReal_comp.mul_const
        ⟪b (T.row a k), (D - C) (b (T.col a k))⟫_ℂ).const_add
          ⟪b (T.row a k), C (b (T.col a k))⟫_ℂ)
  unfold wick insertion twoLeg
  rw [map_sum, ← Finset.sum_add_distrib]
  refine HasDerivAt.sum (A := fun a x =>
    T.coeff a x * ∏ k ∈ T.edges a, entry b T C D a k x) (fun a ha => ?_)
  have dp := HasDerivAt.finset_prod (u := T.edges a)
    (f := entry b T C D a) (f' := fun k =>
      ⟪b (T.row a k), (D - C) (b (T.col a k))⟫_ℂ) (fun k _ => de a k)
  simp only [map_smul, map_sum, traceRead_edge, smul_eq_mul]
  exact ((T.smooth a ha x).hasDerivAt.mul dp)

/-- The hypotheses are on signed sums before taking norms. They are
equivalent off zeros to bounds on the two normalized responses. -/
theorem wick_pressure {r j g : ℝ}
    (htr : TraceBound (D - C) r)
    (h0 : wick b T C D 0 ≠ 0)
    (hresp : ∀ x ∈ Icc (0 : ℝ) 1, wick b T C D x ≠ 0 →
      ‖insertion b T C D x‖ ≤ j * ‖wick b T C D x‖ ∧
      ‖twoLeg b T C D x‖ ≤ g * ‖wick b T C D x‖) :
    (∀ x ∈ Icc (0 : ℝ) 1, wick b T C D x ≠ 0) ∧
    |Real.log ‖wick b T C D 1‖ - Real.log ‖wick b T C D 0‖| ≤ j + r * g := by
  refine log_pressure (fun x _ => wick_deriv b T C D x) (fun x hx hz => ?_) h0
  obtain ⟨h₁, h₂⟩ := hresp x hx hz
  rw [add_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add h₁
    ((htr.test _).trans (mul_le_mul_of_nonneg_left h₂ ((norm_nonneg _).trans htr.op))))

end XuGap.Sprint04

#print axioms XuGap.Sprint04.traceRead_edge
#print axioms XuGap.Sprint04.entry_endpoints
#print axioms XuGap.Sprint04.wick_deriv
#print axioms XuGap.Sprint04.wick_pressure
