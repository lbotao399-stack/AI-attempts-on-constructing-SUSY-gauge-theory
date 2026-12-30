import XuGap.ActualD01SpectralProjection

/-! The literal mass-independent energy frame works for every sea mass, including zero. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}

def raised (m d : ℝ) : ℝ := m^2 + (1-m^2)*d

def chosen (U : Config n) (keep : ℝ → Bool) : Finset (Slot n) :=
  univ.filter fun i => keep (energyEigen U i)

theorem energy_rank (U : Config n) (keep : ℝ → Bool) :
    (energyMask U keep).rank ≤ (chosen U keep).card := by
  classical
  unfold energyMask spec
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [rank_diagonal,Fintype.card_subtype]
  unfold chosen
  apply card_le_card
  intro i h
  rw [mem_filter] at h ⊢
  refine ⟨h.1,?_⟩
  by_contra e
  exact h.2 (by simp [e])

theorem raised_nonneg (ha : 0 ≤ m) (hb : m ≤ 1) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ raised m d :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith) hd)

theorem raised_floor (ha : 0 ≤ m) (hb : m ≤ 1) {d : ℝ} (hd : 0 ≤ d) :
    m^2 ≤ raised m d :=
  le_add_of_nonneg_right (mul_nonneg (by nlinarith) hd)

theorem raised_bound {d : ℝ} (hd : 0 ≤ d) (h : d ≤ b^2) :
    raised m d ≤ m^2+b^2 := by
  unfold raised
  nlinarith [mul_nonneg (sq_nonneg m) hd]

theorem massive_energy (ha : gaugeDensity β U ≠ 0) (m : ℝ) :
    star (massive U m) * massive U m =
      spec (energyFrame U) (raised m ∘ energyEigen U) := by
  have e : raised m ∘ energyEigen U = m^2 • (1 : Slot n → ℝ) +
      (1-m^2) • energyEigen U := by
    funext i
    simp [raised]
  rw [e,spec_add,spec_smul,spec_smul,spec_one _ (energyFrame_unitary_right U),
    ← energy_spectral,inverseEnergy,massive,star_add,star_smul,star_smul,star_one]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Complex.star_def,Complex.conj_ofReal,map_sub,map_one,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow, actual_overlap_circle β U ha]
  module

#print axioms SoftRank.raised
#print axioms SoftRank.chosen
#print axioms SoftRank.energy_rank
#print axioms SoftRank.raised_nonneg
#print axioms SoftRank.raised_floor
#print axioms SoftRank.raised_bound
#print axioms SoftRank.massive_energy

end SoftRank
end
