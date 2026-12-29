import XuGap.Sprint26Clutched

/-!
# What a full-kernel test alone can certify

A complement bound for the full kernel plus four true plus samples
and a total upper count suffice. No opposite floor is used as an input.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {P F : Submodule ℂ E} {r c β : ℝ}

/-- Splitting a kernel into two orthogonal sectors does not mix a plus
sample with the minus sector. -/
theorem pr_join_left {A B : Submodule ℂ E} (orth : A ≤ Bᗮ)
    {x : E} (hx : x ∈ Bᗮ) : pr (A ⊔ B) x = pr A x := by
  have q : pr Aᗮ x ∈ (A ⊔ B)ᗮ := by
    rw [← inf_orthogonal]
    exact ⟨pr_mem _ _, pr_rest orth hx⟩
  have e := congrArg (pr (A ⊔ B)) (pr_split A x)
  rw [map_add, pr_self (show pr A x ∈ A ⊔ B from (show A ≤ A ⊔ B from le_sup_left) (pr_mem A x)),
    pr_zero.mpr q, add_zero] at e
  exact e.symm

theorem kernel_plus_projection {x : E} (hx : x ∈ P) (F : Submodule ℂ E) :
    pr (LinearMap.ker (overlap P F)) x = pr (Fᗮ ⊓ P) x := by
  have p : P ≤ (F ⊓ Pᗮ)ᗮ :=
    P.le_orthogonal_orthogonal.trans (orthogonal_le inf_le_right)
  rw [overlap_kernel]
  exact pr_join_left (inf_le_right.trans p) (p hx)

theorem kernel_minus_projection {x : E} (hx : x ∈ Pᗮ) (F : Submodule ℂ E) :
    pr (LinearMap.ker (overlap P F)) x = pr (F ⊓ Pᗮ) x := by
  have p : Pᗮ ≤ (Fᗮ ⊓ P)ᗮ := orthogonal_le inf_le_right
  rw [overlap_kernel, sup_comm]
  exact pr_join_left (inf_le_right.trans p) (p hx)

theorem counted_samples {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {T : E →ₗ[ℂ] E} (hc : 0 < c)
    (gap : ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ≤ ‖T z‖)
    (hr : 0 ≤ r) (hb : 0 ≤ β)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (res : ∀ i, ‖T (v i)‖ ≤ β)
    (small : Fintype.card ι * (r + (β/c)^2) < 1) :
    finrank ℂ (span ℂ (Set.range fun i => pr (LinearMap.ker T) (v i))) = Fintype.card ι :=
  sample_rank (add_nonneg hr (sq_nonneg _)) small (sampled_projection_entries hc hb gap gram res)

/-- A literal full-kernel alternative to a separate opposite-gap input.
Only an upper count, a gap off the full kernel, and the four sampled
plus columns are required. The opposite gap is then a conclusion. -/
theorem four_from_full_kernel {v : Fin 4 → E}
    (hc : 0 < c)
    (gap : ∀ z ∈ (LinearMap.ker (overlap P F))ᗮ, c * ‖z‖ ≤ ‖overlap P F z‖)
    (upper : finrank ℂ (LinearMap.ker (overlap P F)) ≤ 4)
    (plus : ∀ i, v i ∈ P) (hr : 0 ≤ r) (hb : 0 ≤ β)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (res : ∀ i, ‖overlap P F (v i)‖ ≤ β)
    (small : 4 * (r + (β/c)^2) < 1) :
    let K := LinearMap.ker (overlap P F)
    span ℂ (Set.range fun i => pr K (v i)) = K ∧ K = Fᗮ ⊓ P ∧
    finrank ℂ K = 4 ∧ F ⊓ Pᗮ = ⊥ ∧
    (∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖) := by
  let K := LinearMap.ker (overlap P F)
  let U := span ℂ (Set.range fun i => pr K (v i))
  have card : finrank ℂ U = 4 := by
    simpa [U, K] using counted_samples hc gap hr hb gram res (by simpa using small)
  have sub : U ≤ Fᗮ ⊓ P := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    change pr (LinearMap.ker (overlap P F)) (v i) ∈ Fᗮ ⊓ P
    rw [kernel_plus_projection (plus i)]
    exact pr_mem _ _
  have inside : Fᗮ ⊓ P ≤ K := by unfold K; rw [overlap_kernel]; exact le_sup_left
  have h := sub.trans inside
  have eq := Submodule.eq_of_le_of_finrank_eq h
    (le_antisymm (Submodule.finrank_mono h) (upper.trans card.ge))
  have kp : K = Fᗮ ⊓ P := le_antisymm (eq ▸ sub) inside
  have opp : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖pr Fᗮ w‖ := by
    intro w hw
    have q := gap w (orthogonal_le (show K ≤ P from kp.le.trans inf_le_right) hw)
    rwa [overlap_minus hw] at q
  have kc : finrank ℂ K = 4 := by rw [← eq]; exact card
  exact ⟨eq, kp, kc, full_minus hc opp, opp⟩

/-- A genuine six-column input cannot have both small Gram error and
arbitrarily small residual relative to a four-dimensional kernel gap. -/
theorem six_obstruction {v : Fin 6 → E} {T : E →ₗ[ℂ] E} (hc : 0 < c)
    (gap : ∀ z ∈ (LinearMap.ker T)ᗮ, c * ‖z‖ ≤ ‖T z‖)
    (upper : finrank ℂ (LinearMap.ker T) ≤ 4)
    (hr : 0 ≤ r) (hb : 0 ≤ β)
    (gram : ∀ i j, ‖(if i = j then (1:ℂ) else 0) - ⟪v i,v j⟫_ℂ‖ ≤ r)
    (res : ∀ i, ‖T (v i)‖ ≤ β) :
    1 ≤ 6 * (r + (β/c)^2) := by
  by_contra! small
  have e := counted_samples hc gap hr hb gram res (by simpa using small)
  have q : span ℂ (Set.range fun i => pr (LinearMap.ker T) (v i)) ≤ LinearMap.ker T := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact pr_mem _ _
  rw [Fintype.card_fin] at e
  have k := Submodule.finrank_mono q
  omega

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.pr_join_left
#print axioms XuGap.Sprint26.kernel_plus_projection
#print axioms XuGap.Sprint26.kernel_minus_projection
#print axioms XuGap.Sprint26.counted_samples
#print axioms XuGap.Sprint26.four_from_full_kernel
#print axioms XuGap.Sprint26.six_obstruction
