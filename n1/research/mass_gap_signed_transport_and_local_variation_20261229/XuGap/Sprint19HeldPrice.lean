import XuGap.Sprint19HeldSlice

/-!
# Perturbation of the conditional law at a common physical held value

The conditional means are compared by the two normal equations. This
retains the covariance change times the held displacement, even when
the two unconditioned transverse means coincide.
-/

noncomputable section
namespace XuGap.Sprint19
open Matrix
open scoped Matrix

variable {I T : Type*} [Fintype I] [Fintype T]

theorem mulVec_frob (M : Matrix I I ℝ) (x : I → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ frobSq M * (x ⬝ᵥ x) := by
  unfold frobSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [sq, dotProduct, mulVec] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) x

theorem dot_add_price (x y : I → ℝ) :
    (x + y) ⬝ᵥ (x + y) ≤ 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have h := dot_nonneg (x - y)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at h
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  linarith only [h]

theorem frob_restrict (e : T ↪ I) (M : Matrix I I ℝ) :
    frobSq (M.submatrix e e) ≤ frobSq M := by
  have h (f : I → ℝ) (hn : ∀ i, 0 ≤ f i) : ∑ t, f (e t) ≤ ∑ i, f i := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_univ_sum_of_nonneg hn
  refine le_trans ?_ (h (fun i => ∑ j, (M i j) ^ 2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact Finset.sum_le_sum fun t _ => h (fun j => (M (e t) j) ^ 2) (fun _ => sq_nonneg _)

variable [DecidableEq I] [DecidableEq T]
  {A P : Chart I} {k u : ℝ}

theorem precision_change (hA : Band A.C k u) (hP : Band P.C k u) :
    frobSq (P.Q - A.Q) ≤ k ^ 4 * frobSq (A.C - P.C) := by
  rw [Chart.marginal_resolvent, show k ^ 4 = k ^ 2 * k ^ 2 by ring, mul_assoc (k ^ 2)]
  exact (Chart.precision_right (A := A) hA _).trans
    (mul_le_mul_of_nonneg_left (Chart.precision_left (A := P) hP _) (sq_nonneg _))

namespace Slice
variable (e : T ↪ I) (hA : Band A.C k u) (hP : Band P.C k u) (s : I → ℝ)

theorem fiber_band : Band (fiber e (A := A) hA s).C k u := by
  have h := block_band e (A := A) hA
  refine ⟨hA.kpos, hA.upos, (fiber e (A := A) hA s).symm, ?_, ?_⟩
  · intro x
    have r := h.inverse_lower x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hA.kpos, mul_comm _ k] at r
    exact r
  · exact fun x => (Chart.precision_bound (A := h.chart 0) h x).1

/-- Any completion of the held data bounds the displacement at the conditional mode.
In particular one can fill the free coordinates with the A mean. -/
theorem residual_bound (x : T → ℝ) :
    let r := residual e (A := A) hA s
    let v := s + push e x - A.m
    r ⬝ᵥ r ≤ u * (k * (v ⬝ᵥ v)) := by
  intro r v
  have lo := hA.inverse_lower r
  rw [← show A.Q = A.C⁻¹ from (Matrix.inv_eq_left_inv A.left).symm,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hA.upos, mul_comm _ u] at lo
  refine lo.trans (mul_le_mul_of_nonneg_left (le_trans ?_
    (Chart.precision_bound (A := A) hA v).1) hA.upos.le)
  have eq := square_split e hA s x
  dsimp only at eq
  rw [show v ⬝ᵥ A.Q *ᵥ v = _ from eq]
  exact le_add_of_nonneg_right ((block_band e (A := A) hA).nonneg _)

theorem difference_equation :
    let X := fiber e (A := A) hA s
    let Y := fiber e (A := P) hP s
    let r := residual e (A := A) hA s
    Y.Q *ᵥ (X.m - Y.m) =
      (((P.Q - A.Q) *ᵥ r + P.Q *ᵥ (A.m - P.m)) ∘ e) := by
  intro X Y r
  let t := residual e (A := P) hP s
  have d : push e (X.m - Y.m) = r - t + (A.m - P.m) := by
    rw [push_sub]
    change _ = (s + push e X.m - A.m) - (s + push e Y.m - P.m) + (A.m - P.m)
    abel
  have zA : (A.Q *ᵥ r) ∘ e = 0 := stationary e hA s
  have zP : (P.Q *ᵥ t) ∘ e = 0 := stationary e hP s
  change P.Q.submatrix e e *ᵥ _ = _
  rw [← restrict_mul, d, mulVec_add, mulVec_sub, sub_mulVec]
  funext i
  have za : (A.Q *ᵥ r) (e i) = 0 := congrFun zA i
  have zp : (P.Q *ᵥ t) (e i) = 0 := congrFun zP i
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, za, zp]

theorem drift (c m : ℝ) (hc : frobSq (A.C - P.C) ≤ c)
    (hm : (A.m - P.m) ⬝ᵥ (A.m - P.m) ≤ m) :
    let X := fiber e (A := A) hA s
    let Y := fiber e (A := P) hP s
    let r := residual e (A := A) hA s
    (X.m - Y.m) ⬝ᵥ (X.m - Y.m) ≤ u ^ 2 * (2 * (k ^ 4 * c * (r ⬝ᵥ r) + k ^ 2 * m)) := by
  intro X Y r
  let v := (P.Q - A.Q) *ᵥ r + P.Q *ᵥ (A.m - P.m)
  have eq : Y.Q *ᵥ (X.m - Y.m) = v ∘ e := difference_equation e hA hP s
  have he : Y.C *ᵥ (v ∘ e) = X.m - Y.m := by
    rw [← eq, mulVec_mulVec, Y.right, one_mulVec]
  have b := block_band e (A := P) hP
  have hg : (Y.C *ᵥ (v ∘ e)) ⬝ᵥ (Y.C *ᵥ (v ∘ e)) ≤ u ^ 2 * ((v ∘ e) ⬝ᵥ (v ∘ e)) :=
    (Chart.precision_bound (A := b.chart 0) b _).2
  rw [he] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left ((restrict_dot e v).trans ?_) (sq_nonneg _))
  refine (dot_add_price _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · exact (mulVec_frob _ _).trans (mul_le_mul_of_nonneg_right
      ((precision_change hA hP).trans (mul_le_mul_of_nonneg_left hc (by positivity))) (dot_nonneg _))
  · exact (Chart.precision_bound (A := P) hP _).2.trans
      (mul_le_mul_of_nonneg_left hm (sq_nonneg _))

theorem covariance (c : ℝ) (hc : frobSq (A.C - P.C) ≤ c) :
    let X := fiber e (A := A) hA s
    let Y := fiber e (A := P) hP s
    frobSq (X.C - Y.C) ≤ u ^ 4 * (k ^ 4 * c) := by
  intro X Y
  have bA := block_band e (A := A) hA
  have bP := block_band e (A := P) hP
  have r : frobSq (X.C - Y.C) ≤ u ^ 4 * frobSq (Y.Q - X.Q) :=
    precision_change (A := bP.chart 0) (P := bA.chart 0) bP bA
  refine r.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (frob_restrict e (P.Q - A.Q)).trans ((precision_change hA hP).trans
    (mul_le_mul_of_nonneg_left hc (by positivity)))

def price (a k u c m r : ℝ) : ℝ :=
  k ^ 2 * (u ^ 4 * (k ^ 4 * c)) / 2 + a * k * (u ^ 2 * (2 * (k ^ 4 * c * r + k ^ 2 * m)))

theorem entropy {a : ℝ} (ha : 0 < a) (c m : ℝ) (hc : frobSq (A.C - P.C) ≤ c)
    (hm : (A.m - P.m) ⬝ᵥ (A.m - P.m) ≤ m) :
    let X := fiber e (A := A) hA s
    let Y := fiber e (A := P) hP s
    let r := residual e (A := A) hA s
    X.divergence Y a ≤ price a k u c m (r ⬝ᵥ r) := by
  intro X Y r
  have h := Chart.divergence_le (A := X) (P := Y) (fiber_band e hA s) (fiber_band e hP s) ha
  have d := drift e hA hP s c m hc hm
  change (X.m - Y.m) ⬝ᵥ (X.m - Y.m) ≤ _ at d
  rw [show (X.m - Y.m) ⬝ᵥ (X.m - Y.m) = ∑ i, (X.m i - Y.m i) ^ 2 by
    simp only [dotProduct, Pi.sub_apply, sq]] at d
  exact h.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (covariance e hA hP s c hc) (sq_nonneg _)) (by norm_num))
    (mul_le_mul_of_nonneg_left d (mul_nonneg ha.le hA.kpos.le)))

end Slice
end XuGap.Sprint19

#print axioms XuGap.Sprint19.mulVec_frob
#print axioms XuGap.Sprint19.dot_add_price
#print axioms XuGap.Sprint19.frob_restrict
#print axioms XuGap.Sprint19.precision_change
#print axioms XuGap.Sprint19.Slice.fiber_band
#print axioms XuGap.Sprint19.Slice.residual_bound
#print axioms XuGap.Sprint19.Slice.difference_equation
#print axioms XuGap.Sprint19.Slice.drift
#print axioms XuGap.Sprint19.Slice.covariance
#print axioms XuGap.Sprint19.Slice.entropy
