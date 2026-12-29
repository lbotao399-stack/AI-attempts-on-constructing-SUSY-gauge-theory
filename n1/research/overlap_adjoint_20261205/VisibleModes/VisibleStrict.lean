import VisibleModes.VisibleKinetic

/-! Strict kinetic bound on the entire missed subspace. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {J : Type} {n : ℕ} (s : ActualU1ResidualStage)
    (U : s.reference.gaugeConfig) (hu : gaugeDensity s.reference.beta U ≠ 0)
    (hr : 0 < s.rho)
    (X : Matrix (Fin n) s.reference.slots ℂ) (B : Matrix J s.reference.slots ℂ)
local notation "R" => s.reference
local notation "A" => s.reference.spacing


theorem visible_positive {I : Type} [Fintype I] (x : Test I) (hne : x ≠ 0) :
    0 < rowPower x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩

include hu in
theorem visible_strict (b : ℝ) (x : Test s.reference.slots)
    (hx : x ∈ LinearMap.range (visible_cut s U b).mulVecLin) (hne : x ≠ 0) :
    rowPower (overlap U *ᵥ x) < (A*b)^2 * rowPower x := by
  let c := fun t : ℝ => rowPower (conjugated x ᵥ* atom U t)
  have total : ∑ t ∈ heights R U, c t = rowPower x :=
    (resolve_power hu (heights_resolve R hu) (conjugated x)).trans (rowPower_conj x)
  have step (t : ℝ) (ht : t ∈ heights R U) (pos : 0 < c t) : t < (A*b)^2 := by
    have lt : Real.sqrt t < A*b := by
      by_contra! h
      exact pos.ne' (show c t = 0 by unfold c; rw [visible_zero s U hu b t h x hx,rowPower_zero])
    exact (Real.sq_sqrt ((heights_resolve R hu).1 t ht)) ▸
      pow_lt_pow_left₀ lt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  have pos : ∃ i ∈ heights R U, 0 < c i := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos h)) (total.symm ▸ visible_positive x hne)
  obtain ⟨i,hi,pi⟩ := pos
  rw [visible_kinetic s U hu,← total,Finset.mul_sum]
  change ∑ t ∈ heights R U, t * c t < ∑ t ∈ heights R U, (A*b)^2 * c t
  apply Finset.sum_lt_sum
  · intro t ht
    rcases (rowPower_nn (conjugated x ᵥ* atom U t)).eq_or_lt with e|p
    · change 0 = c t at e
      simp only [← e,mul_zero,le_refl]
    · exact (mul_lt_mul_of_pos_right (step t ht p) p).le
  · exact ⟨i,hi,mul_lt_mul_of_pos_right (step i hi pi) pi⟩

#print axioms XuGap.visible_positive
#print axioms XuGap.visible_strict
end XuGap
