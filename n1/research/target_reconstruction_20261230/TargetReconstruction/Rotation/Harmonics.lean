import TargetReconstruction.Rotation.HarmonicGrid

/-! # Finite harmonics by interpolation on a grid of pairs of points -/

namespace TargetReconstruction.Rotation
open Paper Complex Finset
noncomputable section

namespace Harmonic.Grid
variable {N : ℕ} (v : Grid N)

open Polynomial in
private def basis (j : Fin (N+1)) : ℂ[X] :=
  Lagrange.basis univ (fun k => (v.node k : ℂ)) j

private lemma degree_basis (j : Fin (N+1)) : (v.basis j).natDegree = N := by
  rw [basis, Lagrange.natDegree_basis v.injOn (mem_univ j), card_fin, Nat.add_sub_cancel]

private def interp (c : Index N → ℂ) (x : Base) : ℂ :=
  ∑ a, c a * ∏ i, (v.basis (a i)).eval (x i : ℂ)

private lemma at_nodes (c : Index N → ℂ) (a : Index N) : v.interp c (v.nodes a) = c a := by
  unfold interp
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · rw [prod_eq_one, mul_one]
    exact fun i _ => Lagrange.eval_basis_self v.injOn (mem_univ (a i))
  · intro b _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i), mul_zero]
    exact Lagrange.eval_basis_of_ne (v := fun k => (v.node k : ℂ)) hi (mem_univ _)

open Polynomial in
private lemma slice (c : Index N → ℂ) (x : Base) (i : Fin 3) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ t : ℝ,
      v.interp c (Function.update x i t) = p.eval (t : ℂ) := by
  let b (a : Index N) := c a * ∏ k ∈ univ.erase i, (v.basis (a k)).eval (x k : ℂ)
  refine ⟨∑ a, C (b a) * v.basis (a i), ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun a _ => (natDegree_C_mul_le _ _).trans_eq (v.degree_basis _)
  intro t
  rw [interp, eval_finsetSum]
  apply sum_congr rfl
  intro a _
  rw [eval_mul, eval_C, ← prod_erase_mul _ _ (mem_univ i), Function.update_self,
    ← mul_assoc]
  unfold b
  congr 2
  apply prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (mem_erase.mp hk).1]

private lemma sections (c d : Index N → ℂ) :
    Sections N (fun x y => v.interp c x + (y : ℂ) * v.interp d x) := by
  intro x _ _ i _
  obtain ⟨p,hp,he⟩ := v.slice c x i
  obtain ⟨q,hq,he'⟩ := v.slice d x i
  exact ⟨p,q,hp,hq,fun t z _ => by simp only [he, he']⟩

private lemma affine (f : Base → ℝ → ℂ) (a : Index N) :
    ∃ c d : ℂ, ∀ y : ℝ, (∑ i, v.nodes a i ^ 2) + y ^ 2 = 1 →
      f (v.nodes a) y = c + (y : ℂ) * d := by
  let s := ∑ i, v.nodes a i ^ 2
  have hs : s < 1 := by
    have h := sum_le_card_nsmul univ (fun i => v.nodes a i ^ 2) (1/16)
      (fun i _ => (v.small (a i)).le)
    norm_num [nsmul_eq_mul] at h
    unfold s
    linarith
  let z := Real.sqrt (1 - s)
  have hz : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne'
  let d := (f (v.nodes a) z - f (v.nodes a) (-z)) / (2 * (z : ℂ))
  refine ⟨f (v.nodes a) z - (z : ℂ) * d, d, ?_⟩
  intro y hy
  have he : y ^ 2 = z ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hs.le)]
    unfold s
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl | rfl
  · ring
  · rw [ofReal_neg]
    unfold d
    field_simp
    ring

open MvPolynomial

private def embed (p : Polynomial ℂ) (i : Fin 3) : MvPolynomial (Fin 4) ℂ :=
  ∑ j ∈ range (p.natDegree + 1), C (p.coeff j) * X i.castSucc ^ j

private lemma embed_degree (p : Polynomial ℂ) (i : Fin 3) :
    (embed p i).totalDegree ≤ p.natDegree := by
  apply totalDegree_finsetSum_le
  intro j hj
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_pow _ _).trans
  rw [totalDegree_X, mul_one]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

private lemma embed_eval (p : Polynomial ℂ) (i : Fin 3) (x : Space) :
    eval (fun k => (x k : ℂ)) (embed p i) = p.eval (x i.castSucc : ℂ) := by
  simp only [embed, map_sum, map_mul, eval_C, map_pow, eval_X, Polynomial.eval_eq_sum_range]

private def poly (c : Index N → ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ a, C (c a) * ∏ i, embed (v.basis (a i)) i

private lemma poly_degree (c : Index N → ℂ) : (v.poly c).totalDegree ≤ 3*N := by
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply (sum_le_card_nsmul _ _ N (fun i _ =>
    (embed_degree _ i).trans_eq (v.degree_basis (a i)))).trans
  simp

private lemma poly_eval (c : Index N → ℂ) (x : Space) :
    eval (fun k => (x k : ℂ)) (v.poly c) = v.interp c (fun i => x i.castSucc) := by
  simp only [poly, interp, map_sum, map_mul, eval_C, map_prod, embed_eval]

include v in
lemma represent (f : Space → ℂ) (hf : Sections N (fun x y => f (point x y))) :
    ∃ P : MvPolynomial (Fin 4) ℂ, P.totalDegree ≤ 3*N+1 ∧
      ∀ x : Space, ‖x‖ = 1 → f x = at' P fun i => x i := by
  choose c d hd using v.affine (fun x y => f (point x y))
  have he := v.unique hf (v.sections c d) (by
    intro a y hy
    rw [v.at_nodes, v.at_nodes]
    exact hd a y hy)
  refine ⟨v.poly c + X 3 * v.poly d, ?_, ?_⟩
  · apply (totalDegree_add _ _).trans
    refine max_le ((v.poly_degree c).trans (Nat.le_succ _)) ((totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X, add_comm]
    exact Nat.add_le_add_right (v.poly_degree d) _
  intro x hx
  let u : Base := fun i => x i.castSucc
  have hu : point u (x 3) = x := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact point_last _ _
    · exact point_first _ _ _
  have hs : (∑ i, u i ^ 2) + x 3 ^ 2 = 1 := by rw [← point_norm, hu, hx, one_pow]
  have h := he u (x 3) hs
  rw [hu] at h
  rw [at', map_add, map_mul, eval_X, v.poly_eval, v.poly_eval]
  exact h

end Harmonic.Grid

/-- The three circles pairing each spatial coordinate with the last suffice. -/
theorem finiteHarmonics : FiniteHarmonics := by
  intro N
  obtain ⟨v⟩ := Harmonic.grid_exists N
  exact ⟨3*N+1, fun f _ hf => v.represent f (Harmonic.sections_of_trig hf)⟩

end
end TargetReconstruction.Rotation
