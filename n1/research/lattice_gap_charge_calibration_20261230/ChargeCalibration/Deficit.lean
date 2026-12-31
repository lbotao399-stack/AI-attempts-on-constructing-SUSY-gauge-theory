import ChargeCalibration.Speed

namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

/-- Real AP half of the partition bound on the interval. -/
def Upper {fam : CouplingFamily} (S : Disk fam) (B : ℝ) : Prop :=
  ∀ i N, ∀ δ ∈ fam.I,
    Real.exp (-S.w δ i N) * ZA fam δ i N ≤ Real.exp (B * S.L i ^ 4)

variable {fam : CouplingFamily} {S : Disk fam} {B M H n₀ r e η δ : ℝ}

theorem upper_exists (hb : PartitionBound S) : ∃ B, Upper S B := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨B, ?_⟩
  intro i N δ hδ
  have h := (Complex.re_le_norm _).trans (hB i N δ (on_disk S hδ)).1
  rwa [S.F_eq i N δ hδ, Complex.ofReal_re] at h

theorem deficit_floor {i : ℕ} {c : ℕ → ℕ} (hu : Upper S B) (hδ : δ ∈ fam.I)
    (h : LimitsAt S δ i c H r e) : -B ≤ H := by
  have hlim := le_of_tendsto h.vacuum (Eventually.of_forall fun j => hu i (c j) δ hδ)
  have hv : 0 < S.L i ^ 4 := pow_pos (side_pos (fam := fam) fam.lo i) _
  refine le_of_mul_le_mul_left ?_ hv
  linarith [Real.exp_le_exp.mp hlim]

/-- The source uses V₀ = (n₀ d)⁴ and subtracts log D / V₀ from M. -/
noncomputable def deficit (n₀ d M D : ℝ) := M - Real.log D / (n₀*d)^4

theorem physical_units {d : ℝ} (hn : 0 < n₀) (hd : 0 < d) :
    deficit n₀ d M (Real.exp (-(d^4 * H))) = M + H / n₀^4 := by
  rw [deficit, Real.log_exp, mul_pow]
  field_simp
  ring

theorem shifted_nonneg (hn : 0 < n₀) (hb : B / n₀^4 ≤ M) (h : -B ≤ H) :
    0 ≤ M + H / n₀^4 := by
  have ha := div_le_div_of_nonneg_right h (pow_pos hn 4).le
  rw [neg_div] at ha
  linarith

theorem recover_exponent (M H η : ℝ) (hn : 0 < n₀) :
    Real.exp ((M + H / n₀^4) * (η*n₀^4)) =
      Real.exp (M*(η*n₀^4)) * Real.exp (η*H) := by
  rw [← Real.exp_add, add_mul, div_mul_eq_mul_div, mul_comm η (n₀ ^ 4),
    ← mul_assoc H, mul_right_comm H, mul_div_cancel_right₀ _ (pow_pos hn 4).ne', mul_comm H]

end ChargeCalibration

#print axioms ChargeCalibration.upper_exists
#print axioms ChargeCalibration.deficit_floor
#print axioms ChargeCalibration.physical_units
#print axioms ChargeCalibration.shifted_nonneg
#print axioms ChargeCalibration.recover_exponent
