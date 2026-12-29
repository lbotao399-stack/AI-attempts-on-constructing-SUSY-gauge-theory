import ExteriorRead.Expansion
import ExteriorRead.Scalar
import ExteriorRead.Direct

/-! Control the parallel term in the actual two-creation expansion.
The two indicated singular rows may live in the same fine height. -/

namespace ExteriorRead
open Matrix

variable {ι β κ E : Type} [DecidableEq ι] [Fintype ι] [Fintype β] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ξ : E}
    {m R T : ℝ}

namespace Paired
variable (L : Paired ι ξ)

omit [Fintype ι] in
theorem normalize_norm (u : ι → ℂ) (i : ι) :
    ‖L.normalize u i‖ = ‖u i‖ / (1 + |L.t i|^2) := by
  have h : 1 + (L.t i : ℂ)^2 = ((1 + L.t i ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [normalize, norm_div, h, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1 + L.t i ^ 2), sq_abs]

theorem coeff_norm (u v : ι → ℂ) :
    ‖L.coeff u v‖ ≤ ∑ i, |L.t i| / (1 + |L.t i|^2) * ‖u i‖ * ‖v (L.p i)‖ := by
  rw [coeff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, L.normalize_norm, Complex.norm_real, Real.norm_eq_abs]
  exact le_of_eq (by ring)

/-- These constraints are imposed on the two actual endpoint rows.
They only involve one row of a unitary change of basis at a time. -/
structure Evaluation (P : Frame κ β R) (Q : Frame κ β T)
    (u v : κ → ι → ℂ) (m : ℝ) where
  first : ι → EuclideanSpace ℂ β
  second : ι → EuclideanSpace ℂ β
  left : ∀ i, m * ‖first i‖^2 ≤ |L.t i|
  right : ∀ i, m * ‖second i‖^2 ≤ |L.t i|
  eval_left : ∀ k i, ‖u k i‖ = value P (first i) k
  eval_right : ∀ k i, ‖v k (L.p i)‖ = value Q (second i) k

theorem parallel_total (P : Frame κ β R) (Q : Frame κ β T) (u v : κ → ι → ℂ)
    (hr : 0 ≤ R) (ht : 0 ≤ T) (hm : 0 ≤ m)
    (A : L.Evaluation P Q u v m) :
    m * total (fun i j => L.coeff (u i) (v j)) ≤ Fintype.card ι * (R*T) := by
  apply scalar_sum P Q A.first A.second (fun i => |L.t i|) _ hr ht hm
    (fun _ => abs_nonneg _) A.left A.right
  intro i j
  apply (L.coeff_norm _ _).trans
  simp only [A.eval_left, A.eval_right, le_refl]

theorem scalar_total (P : Frame κ β R) (Q : Frame κ β T) (u v : κ → ι → ℂ)
    (b : κ → κ → ℂ)
    (hr : 0 ≤ R) (ht : 0 ≤ T) (hm : 0 ≤ m)
    (A : L.Evaluation P Q u v m)
    (hd : ∀ i j, i ≠ j → b i j = 0) (hb : ∀ i, m * ‖b i i‖ ≤ P.r i * Q.r i) :
    m * total (fun i j => b i j + L.coeff (u i) (v j)) ≤
        ((Fintype.card ι : ℝ)+1)*(R*T) :=
  both_prices b (fun i j => L.coeff (u i) (v j)) hm
    (direct_sum P Q b hr ht hd hb) (L.parallel_total P Q u v hr ht hm A)

end Paired
end ExteriorRead

#print axioms ExteriorRead.Paired.normalize_norm
#print axioms ExteriorRead.Paired.coeff_norm
#print axioms ExteriorRead.Paired.Evaluation
#print axioms ExteriorRead.Paired.parallel_total
#print axioms ExteriorRead.Paired.scalar_total
