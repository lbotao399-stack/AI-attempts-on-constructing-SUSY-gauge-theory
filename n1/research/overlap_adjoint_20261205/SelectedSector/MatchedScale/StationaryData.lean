import SelectedSector.SharedMesh

/-! Signed readings prior to a Tuning. The stationary increments
use the original fixed width and side in sites. The endpoint
measurements may be different in each cutoff and period. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

structure StationaryData (P : Plateaus) (Cg Cf E : ℝ) where
  ug : ℕ → ℕ → ℝ
  uf : ℕ → ℕ → ℝ
  H : ℕ → ℕ → ℕ → ℝ → ℝ
  J : ℕ → ℕ → ℕ → ℝ
  gauge : ∀ i N, ∀ j ≤ N, ∀ᶠ d in 𝓝[>] (0:ℝ), |H i N j d| ≤ Cg
  restricted : ∀ i N, ∀ j < N,
    Tendsto (fun d => H i N (j+1) d - H i N j (P.L₁*d)) (𝓝[>] (0:ℝ))
      (𝓝 (P.atStep ug i N j + 11 * Real.log P.L₁ / (3 * Real.pi^2)))
  thermal : ∀ i N, ∀ j ≤ N,
    |J i N j - 2/(3 * Real.pi^2) * Real.log (P.sites i j)| ≤ Cf
  comparison : ∀ i N, ∀ j < N, |J i N j + P.atStep uf i N j - J i N (j+1)| ≤
    E * ((1 + Real.log (P.sites i j)) / (P.sites i j : ℝ))
  error_nonneg : 0 ≤ E

variable {P : Plateaus} {Cg Cf E : ℝ} (S : StationaryData P Cg Cf E)

def StationaryData.increment (i N j : ℕ) : ℝ :=
  P.atStep S.ug i N j + P.atStep S.uf i N j

theorem StationaryData.shared {l : ℕ} (hl : P.L₁ = 3^l) (i N K j : ℕ) :
    S.increment (i+l*K) N j = S.increment i (N+K) (K+j) := by
  rw [increment,increment,P.atStep_shift hl,P.atStep_shift hl]

theorem StationaryData.prefix (i N s : ℕ) (hs : s ≤ N) :
    |(∑ j ∈ Finset.range s, S.increment i N j) +
      3 / Real.pi^2 * (s * Real.log P.L₁)| ≤ 2*Cg + 2*Cf + 8*E := by
  have hL : 2 ≤ (P.L₁:ℝ) := by exact_mod_cast P.large
  have hg := gauge_sum s (by linarith : 0 < (P.L₁:ℝ))
    (P.atStep S.ug i N) (S.H i N) (fun j hj => S.gauge i N j (hj.trans hs))
    (fun j hj => S.restricted i N j (hj.trans_le hs))
  have hf := thermal_sum s hL ((P.fullMesh 0 N).terminal_ge i) S.error_nonneg
    (P.atStep S.uf i N) (S.J i N)
    (fun j hj => by
      have h := S.thermal i N j (hj.trans hs)
      rw [P.sites_real i j 0 N] at h
      exact h)
    (fun j hj => by
      have h := S.comparison i N j (hj.trans_le hs)
      rw [P.sites_real i j 0 N] at h
      exact h)
  unfold increment
  rw [Finset.sum_add_distrib,abs_le]
  have he : 3 / Real.pi^2 * (s * Real.log P.L₁) =
      s * (11 * Real.log P.L₁ / (3 * Real.pi^2)) -
      s * (2 * Real.log P.L₁ / (3 * Real.pi^2)) := by ring
  rw [he]
  rw [abs_le] at hg hf
  constructor <;> linarith only [hg,hf]

include S in
theorem StationaryData.price : 0 ≤ 2*Cg + 2*Cf + 8*E :=
  (abs_nonneg _).trans (S.prefix 0 0 0 le_rfl)

#print axioms XuGap.SelectedSector.StationaryData
#print axioms XuGap.SelectedSector.StationaryData.increment
#print axioms XuGap.SelectedSector.StationaryData.shared
#print axioms XuGap.SelectedSector.StationaryData.prefix
#print axioms XuGap.SelectedSector.StationaryData.price
end XuGap.SelectedSector
