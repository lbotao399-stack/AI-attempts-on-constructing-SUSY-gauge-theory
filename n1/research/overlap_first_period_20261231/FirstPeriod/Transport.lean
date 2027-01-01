import FirstPeriod.First

/-! A lower bound is transported on the same magnetic lattice by an inverse coupling shift. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem push_point (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (shift : CouplingShift fam l K C₁)
    {η : ℝ}
    (scalar : ∀ i N, ∀ δ ∈ Icc (fam.lo+C₁) fam.hi, ∀ y ∈ Icc (δ-C₁) δ,
      (fam.tr δ).β (i+l*K) N = (fam.tr y).β i (N+K) →
      S.w δ (i+l*K) N ≤ S.w y i (N+K) + η * S.L (i+l*K) ^ 4)
    {i N : ℕ} {y : ℝ} (hy : y ∈ Icc (fam.lo+C₁) (fam.hi-C₁)) {A : ℝ}
    (h : Real.exp (-(A*S.L i ^ 4)) ≤ ‖S.FP i (N+K) y‖) :
    ∃ x ∈ fam.I, Real.exp (-(η*S.L (i+l*K) ^ 4 + A*S.L i ^ 4)) ≤ ‖S.FP (i+l*K) N x‖ := by
  obtain ⟨x,hx,e⟩ := reach shift h0 i N hy
  have hxi : x ∈ fam.I := ⟨by linarith [hx.1,hy.1], by linarith [hx.2,hy.2]⟩
  have hyi : y ∈ fam.I := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have s := scalar i N x ⟨by linarith [hx.1,hy.1], hxi.2⟩ y ⟨by linarith [hx.2], hx.1⟩ e
  refine ⟨x, hxi, ?_⟩
  rw [norm_FP hyi] at h
  rw [norm_FP hxi, same_ZP lat hK shift i N e]
  have a := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(η*S.L (i+l*K)^4))).le
  rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add, ← neg_add] at a
  exact a.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith))
    (magnetic_pos fam y _ _).le)

end FirstPeriod

#print axioms FirstPeriod.push_point
