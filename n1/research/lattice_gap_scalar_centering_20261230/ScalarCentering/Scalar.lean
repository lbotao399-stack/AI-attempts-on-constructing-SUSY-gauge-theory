import ScalarCentering.Center

/-! Physical normalization. Allow coefficients acting on both real components
of a complex profile, or vectors of bilinear directions. -/
namespace ScalarCentering

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n m : ℕ} {a b : ℝ}

abbrev Density (m : ℕ) (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] := Grid m → E →ₗ[ℝ] G

/-- A periodically repeated degree-one coefficient on the original fine sites. -/
noncomputable def raw (n : ℕ) (b : ℝ) (c : Density m E G) (f : Point → E) : G :=
  (b ^ 4) • ∑ y : Grid (n*m), c ((tiles n m).symm y).2 (f (site b y))

noncomputable def averaged (n : ℕ) (b : ℝ) (c : Density m E G) (f : Point → E) : G :=
  mean (fun r => c r (fineTotal (n*m) b f))

/-- Evaluation on a-periodic profiles only needs one set of residues.
No bound on the sum of the absolute coefficients is assumed. -/
noncomputable def root (b : ℝ) (c : Density m E G) (g : Point → E) : G :=
  (b ^ 4) • ∑ r, c r (g (site b r))

theorem root_raw (hab : a = m * b) (c : Density m E G) (f : Point → E) :
    root b c (gridSum n a f) = (a ^ 4) • raw n b c f := by
  unfold root raw gridSum
  rw [tiles_sum (n := n) (m := m)]
  simp only [tiles_site hab, Equiv.symm_apply_apply, map_smul, map_sum,
    ← Finset.smul_sum]
  rw [smul_comm (b ^ 4)]

theorem root_mean [NeZero m] (hab : a = m * b) (c : Density m E G) (v : E) :
    root b c (fun _ => v) = (a ^ 4) • mean (fun r => c r v) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  unfold root mean
  rw [smul_smul, hab, mul_pow, mul_comm ((m : ℝ)^4), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 4 hm), mul_one]

theorem scalar_identity [NeZero m] (hab : a = m * b) (c : Density m E G) (f : Point → E) :
    root b c (centered n m a b f) = (a ^ 4) • (raw n b c f - averaged n b c f) := by
  have he : root b c (centered n m a b f) =
      root b c (gridSum n a f) - root b c (fun _ => fineTotal (n*m) b f) := by
    simp only [root, centered, map_sub, Finset.sum_sub_distrib, smul_sub]
  rw [he, root_raw hab, root_mean hab, smul_sub]
  rfl

end ScalarCentering

#print axioms ScalarCentering.root_raw
#print axioms ScalarCentering.root_mean
#print axioms ScalarCentering.scalar_identity
