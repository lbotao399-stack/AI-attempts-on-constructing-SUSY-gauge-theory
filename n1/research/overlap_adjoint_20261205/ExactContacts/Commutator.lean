import ExactContacts.Returns

/-!
# Inserting the physical commutator

The operator norm is the Euclidean one on all site, spin and adjoint
color slots together, in lattice units. The only small constant used
below comes from the collar in U01.
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
  XuGap.ActualU2SpinReality XuGap.ActualU1AdmittedPolarityU01

namespace ExactContacts
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem entry_le (A : Op n) (i j : Slot n) : ‖A i j‖ ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1 : ℂ)
  have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec v)
  simpa [Matrix.mulVec, dotProduct, v, EuclideanSpace.single_apply, mul_ite] using h

theorem diff_bound (U : Config n) (μ : Fin 4) : ‖wilsonDiff U μ‖ ≤ 1 := by
  have e : ‖shift U μ‖ = 1 :=
    XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (actual_shift_unitaryL U μ)
  rw [wilsonDiff, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _)).trans ?_
  rw [norm_star, e]
  norm_num

theorem spin_bound (U : Config n) (ds : List (Fin 4)) : ‖spinDiffs U ds‖ ≤ 1 := by
  induction ds with
  | nil => simp [spinDiffs]
  | cons μ ds ih =>
    change ‖wilsonDiff U μ * spinDiffs U ds‖ ≤ _
    exact (norm_mul_le ..).trans (mul_le_one₀ (diff_bound U μ) (norm_nonneg _) ih)

def curl (U : Config n) (μ ν : Fin 4) : Op n :=
  wilsonDiff U μ * wilsonDiff U ν - wilsonDiff U ν * wilsonDiff U μ

theorem curl_bound {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    (μ ν : Fin 4) : ‖curl U μ ν‖ ≤ 1 / 40 := by
  let W := actualWilsonFrame U
  have q : XuGap.ActualU1WilsonGapAlgebraU01.Switch (W.T ν) (W.T μ) (1 / 40) := by
    rcases lt_trichotomy ν μ with a | a | a
    · exact shift_commutator_admitted β U h _ _ a
    · rw [a]
      unfold XuGap.ActualU1WilsonGapAlgebraU01.Switch
      simp
    · exact (shift_commutator_admitted β U h _ _ a).symm
  exact W.diff_switch (W.diff_switch q).symm

theorem curl_transpose (U : Config n) (μ ν : Fin 4) : (curl U μ ν)ᵀ = -curl U μ ν := by
  simp only [curl, Matrix.transpose_sub, Matrix.transpose_mul, diff_transpose, neg_mul_neg, neg_sub]

theorem curl_star (U : Config n) (μ ν : Fin 4) : star (curl U μ ν) = -curl U μ ν := by
  have d (ρ : Fin 4) : star (wilsonDiff U ρ) = -wilsonDiff U ρ :=
    (actualWilsonFrame U).diff_skew ρ
  rw [curl, star_sub, star_mul, star_mul, d, d, neg_mul_neg, neg_mul_neg, neg_sub]

/-- One adjacent interchange in an arbitrary covariant word. -/
theorem swap_diff (U : Config n) (a b : List (Fin 4)) (μ ν : Fin 4) :
    spinDiffs U (a ++ μ :: ν :: b) - spinDiffs U (a ++ ν :: μ :: b) =
      spinDiffs U a * curl U μ ν * spinDiffs U b := by
  rw [spin_append, spin_append]
  change spinDiffs U a * (wilsonDiff U μ * (wilsonDiff U ν * spinDiffs U b)) -
    spinDiffs U a * (wilsonDiff U ν * (wilsonDiff U μ * spinDiffs U b)) = _
  simp only [curl, sub_mul, mul_sub, mul_assoc]

theorem swap_bound {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    (a b : List (Fin 4)) (μ ν : Fin 4) :
    ‖spinDiffs U (a ++ μ :: ν :: b) - spinDiffs U (a ++ ν :: μ :: b)‖ ≤ 1 / 40 := by
  rw [swap_diff]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (spin_bound U b)).trans ?_)
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (spin_bound U a)).trans ?_)
  exact curl_bound h μ ν

theorem spin_diagonal (U : Config n) (ds : List (Fin 4)) {i j : Slot n}
    (h : spinDiffs U ds i j ≠ 0) : i.2.1 = j.2.1 := by
  induction ds generalizing i with
  | nil =>
    have e : i = j := by
      by_contra a
      simp [spinDiffs, Matrix.one_apply, a] at h
    rw [e]
  | cons μ ds ih =>
    change (wilsonDiff U μ * spinDiffs U ds) i j ≠ 0 at h
    obtain ⟨k, a, b⟩ := through h
    refine Eq.trans ?_ (ih b)
    by_contra d
    have : k.2.1 ≠ i.2.1 := Ne.symm d
    simp [wilsonDiff, shift, Matrix.star_apply, d, this] at a

theorem spin_entry (U : Config n) (ds : List (Fin 4)) (x : Site n)
    (α β : Fin 4) (i j : Fin 3) :
    (spinDiffs U ds * (charge (n := n))) (x,α,i) (x,β,j) =
      spinDiffs U ds (x,α,i) (x,α,j) * chargeSpin α β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x,α,j)]
  · simp [charge, liftSpin]
  · rintro ⟨y,γ,k⟩ _ e
    by_cases s : spinDiffs U ds (x,α,i) (y,γ,k) = 0
    · exact mul_eq_zero_of_left s _
    have eq : α = γ := spin_diagonal U ds s
    have a : ¬ (y = x ∧ k = j) := fun h => e (by rw [h.1, h.2, eq])
    simp [charge, liftSpin, a]
  · simp

theorem kernel_entry (U : Config n) (ds es : List (Fin 4)) (x : Site n)
    (α β : Fin 4) (i j : Fin 3) :
    kernel U ds es (x,α,i) (x,β,j) =
      (-1 : ℂ) ^ es.length * (spinDiffs U (ds ++ es.reverse) (x,α,i) (x,α,j) *
        chargeSpin α β) := by
  rw [kernel_path, Matrix.smul_apply, smul_eq_mul, spin_entry]

end ExactContacts
