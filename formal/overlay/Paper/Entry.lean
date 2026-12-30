import Mathlib

/-! # The entry channel reaches the whole half

A matrix with invertible upper off-diagonal blocks and zeros
strictly above those blocks is observable from its first row of
blocks. The first N powers suffice. No eigenvalue simplicity or
commutation of the blocks is required. -/

namespace Paper.Entry
open Matrix NormedSpace Filter Set
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
variable {n : ℕ} [NeZero n] {α : Type} [Fintype α] [DecidableEq α]

/-- Vanishing in the first block through power n-1 implies w = 0. -/
theorem first_block (H : Matrix (Fin n × α) (Fin n × α) ℂ)
    (band : ∀ i j : Fin n, i.val + 1 < j.val → ∀ p q, H (i,p) (j,q) = 0)
    (edge : ∀ i j : Fin n, j.val = i.val + 1 →
      IsUnit (H.submatrix (Prod.mk i) (Prod.mk j)))
    (w : Fin n × α → ℂ) (first : ∀ k < n, ∀ p, ((H^k) *ᵥ w) (0,p) = 0) :
    w = 0 := by
  have rows (j : Fin n) : ∀ k : ℕ, k + j.val < n →
      ∀ p, ((H^k) *ᵥ w) (j,p) = 0 := by
    induction j using Fin.strong_induction_on with
    | h j ih =>
      intro k hk
      by_cases z : j.val = 0
      · have : j = 0 := Fin.ext z
        subst j
        exact first k (by omega)
      let i : Fin n := ⟨j.val-1,by omega⟩
      have e : j.val = i.val + 1 := by simp [i]; omega
      have y := ih i (by omega) (k+1) (by omega)
      let B := H.submatrix (Prod.mk i) (Prod.mk j)
      have t : B *ᵥ (fun q => ((H^k) *ᵥ w) (j,q)) = B *ᵥ 0 := by
        rw [mulVec_zero]
        funext p
        have a := y p
        rw [pow_succ',← mulVec_mulVec,mulVec,dotProduct,Fintype.sum_prod_type,
          Finset.sum_eq_single j] at a
        · exact a
        · intro l _ hl
          refine Finset.sum_eq_zero fun q _ => ?_
          rcases lt_or_gt_of_ne hl with hl | hl
          · rw [ih l hl k (by omega) q,mul_zero]
          · rw [band i l (by omega) p q,zero_mul]
        · simp
      exact congrFun (mulVec_injective_of_isUnit (edge i j e) t)
  funext ⟨j,p⟩
  simpa using rows j 0 (by omega) p

/-- A vector whose evolved first block vanishes on an open interval is zero.
Use an interior time, so ordinary derivatives suffice at every order. -/
theorem first_exp (H : Matrix (Fin n × α) (Fin n × α) ℂ)
    (band : ∀ i j : Fin n, i.val + 1 < j.val → ∀ p q, H (i,p) (j,q) = 0)
    (edge : ∀ i j : Fin n, j.val = i.val + 1 →
      IsUnit (H.submatrix (Prod.mk i) (Prod.mk j)))
    {u : ℝ} (hu : 0 < u) (w : Fin n × α → ℂ)
    (first : ∀ s ∈ Ioo (0:ℝ) u, ∀ p, (exp (s • H) *ᵥ w) (0,p) = 0) :
    w = 0 := by
  let L (p : α) : Matrix (Fin n × α) (Fin n × α) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A => (A *ᵥ w) (0,p)
      map_add' := by intros; simp [add_mulVec]
      map_smul' := by intros; simp [smul_mulVec] }
  have rows (p : α) (k : ℕ) : ∀ s ∈ Ioo (0:ℝ) u,
      L p (H ^ k * exp (s • H)) = 0 := by
    induction k with
    | zero =>
      intro s hs
      rw [pow_zero,one_mul]
      exact first s hs p
    | succ k ih =>
      intro s hs
      have d := (L p).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_exp_smul_const' H s).const_mul (H^k))
      have z := (hasDerivAt_const s (0:ℂ)).congr_of_eventuallyEq
        (show (fun t : ℝ => (L p).toContinuousLinearMap (H^k * exp (t • H))) =ᶠ[𝓝 s]
          fun _ => (0:ℂ) from by filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using ih t ht)
      rw [pow_succ,mul_assoc]
      exact d.unique z
  obtain ⟨t,ht⟩ := exists_between hu
  apply mulVec_injective_of_isUnit (Matrix.isUnit_exp (t • H))
  rw [mulVec_zero]
  apply first_block H band edge
  intro k _ p
  rw [mulVec_mulVec]
  exact rows p k t ht

end
end Paper.Entry
