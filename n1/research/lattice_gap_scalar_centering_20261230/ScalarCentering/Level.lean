import ScalarCentering.Packet

namespace ScalarCentering

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n m : ℕ} [NeZero n] [NeZero m] {a b ρ A H W : ℝ}
    {c : Density m E G} {f : Point → E}

/-- One centered summand before the sign in (19a). -/
theorem tail_level (hab : a = m * b) (ha : 0 < a) (hρ : 0 ≤ ρ)
    (h : OneRoot a b ρ A c) (hp : OnTorus (n * a) f) {B : ℝ} (hB : 0 ≤ B)
    (hv : Variation a B (gridSum n a f)) :
    ‖raw n b c f - averaged n b c f‖ ≤ A * (B * (a + ρ)) / a ^ 4 := by
  have he := packet_cost hab ha hρ h hp hB hv
  rw [scalar_identity hab, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ a ^ 4), mul_comm] at he
  exact (le_div_iff₀ (by positivity : 0 < a ^ 4)).mpr he

theorem total_bound (hab : a = m * b) (ha : 0 < a) (hW : 0 ≤ W)
    (hs : Localized (n * a) W f) (hv : ∀ x, ‖f x‖ ≤ H) :
    ‖fineTotal (n*m) b f‖ ≤ (W + a) ^ 4 * H := by
  rw [← exact_center hab]
  exact mean_bound (fun _ => grid_bound ha hW hs hv _)

/-- The finitely many coarser levels contribute only their means. -/
theorem head_level (hab : a = m * b) (ha : 0 < a) (hA : 0 ≤ A)
    (h : OneRoot a b ρ A c) (hW : 0 ≤ W)
    (hs : Localized (n * a) W f) (hv : ∀ x, ‖f x‖ ≤ H) :
    ‖averaged n b c f‖ ≤ A * ((W + a) ^ 4 * H) / a ^ 4 := by
  have he := root_constant h (fineTotal (n*m) b f)
  rw [root_mean hab, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ a ^ 4), mul_comm] at he
  exact (le_div_iff₀ (by positivity : 0 < a ^ 4)).mpr
    (he.trans (mul_le_mul_of_nonneg_left (total_bound hab ha hW hs hv) hA))

end ScalarCentering

#print axioms ScalarCentering.tail_level
#print axioms ScalarCentering.total_bound
#print axioms ScalarCentering.head_level
