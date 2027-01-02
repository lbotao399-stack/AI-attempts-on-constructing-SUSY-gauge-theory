import DiagonalSeries

/-! # Exact enumeration and geometric growth of the diagonal sum -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} {j : ℕ} (x : Fin j → Lattice N) (hx : Function.Injective x)
include hx

/-- Each site can carry a different weight in either chirality. -/
theorem bilinearSublists_expand {R : Type*} [CommSemiring R] (f : Lattice N × Bool → R) :
    (∑ u ∈ bilinearSublists x, (u.map f).prod) =
      ∏ i, (1 + (f (x i,false) + f (x i,true))) := by
  induction j with
  | zero => simp [bilinearSublists,Finset.filter_singleton]
  | succ j ih =>
    have ht : Function.Injective (fun i : Fin j => x i.succ) :=
      fun _ _ h => Fin.succ_injective _ (hx h)
    rw [bilinearSublists_sum_succ x hx,Fin.prod_univ_succ,
      ← ih (fun i => x i.succ) ht,Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by
      simp only [List.map_cons,List.prod_cons,add_mul,one_mul]

theorem bilinearSublists_series {R : Type*} [CommSemiring R] (a : R) :
    (∑ u ∈ bilinearSublists x, a^u.length) = (1 + 2*a)^j := by
  simpa only [List.map_const',List.prod_replicate,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,two_mul] using bilinearSublists_expand x hx (fun _ => a)

theorem bilinearSublists_card : (bilinearSublists x).card = 3^j := by
  simpa using bilinearSublists_series x hx (1:ℕ)

variable (d : ℝ) (F : (GaugeField (N*2) → Grassmann N) → ℂ)

theorem diagonalSum_le {B : ℝ} (h : ∀ u ∈ bilinearSublists x,
    (d^2/2)^u.length * ‖F (diagonalProduct u)‖ ≤ B) :
    diagonalSum x d F ≤ (3:ℝ)^j * B := by
  unfold diagonalSum
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const,bilinearSublists_card x hx,nsmul_eq_mul]
  push_cast
  rfl

theorem diagonalSum_product {C : ℝ} (f : Lattice N × Bool → ℝ)
    (h : ∀ u ∈ bilinearSublists x, ‖F (diagonalProduct u)‖ ≤ C * (u.map f).prod) :
    diagonalSum x d F ≤
      C * ∏ i, (1 + d^2/2 * (f (x i,false) + f (x i,true))) := by
  let g := fun p => d^2/2 * f p
  have e (u : List (Lattice N × Bool)) : (u.map g).prod = (d^2/2)^u.length * (u.map f).prod := by
    induction u with
    | nil => simp
    | cons p u ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
      unfold g
      ring
  have he := bilinearSublists_expand x hx g
  simp only [g,← mul_add] at he
  rw [diagonalSum,← he,Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [show (u.map fun p => d^2/2 * f p).prod = _ from e u,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h u hu) (by positivity)

theorem diagonalSum_growth {C A : ℝ}
    (h : ∀ u ∈ bilinearSublists x, ‖F (diagonalProduct u)‖ ≤ C * A^u.length) :
    diagonalSum x d F ≤ C * (1 + d^2*A)^j := by
  rw [diagonalSum,show 1 + d^2*A = 1 + 2*(d^2/2*A) by ring,
    ← bilinearSublists_series x hx,Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [mul_pow (d^2/2),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h u hu) (by positivity)

end
end Paper.Occupied
