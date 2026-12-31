import ChargeCalibration.Deficit
import ChargeCalibration.Enlarge
import ChargeCalibration.Realization

namespace ChargeCalibration
open Filter Topology Set LatticeGap LatticeDag.Energy

noncomputable def volume (n₀ : ℝ) (k : ℕ) : ℝ :=
  (n₀ * ((1/2 : ℝ) * (1/3 : ℝ)^k))^4

theorem volume_nonneg (n₀ : ℝ) (k : ℕ) : 0 ≤ volume n₀ k :=
  by
    unfold volume
    positivity

/-- The future supplier has to provide readings for one cell, for each
positive pair of limits. There is no energy argument. The numbers a,m
link the two measurements and cannot be refitted for the stress. -/
def Available {fam : CouplingFamily} (S : Disk fam) (n₀ M : ℝ) (k : ℕ) (d : Cell) : Prop :=
  ∀ i, ∀ δ ∈ Ioo fam.lo fam.hi, ∀ c : ℕ → ℕ, StrictMono c →
  ∀ D r : ℝ, 0 < D → 0 < r →
    Tendsto (fun j => Real.exp (-S.w δ i (c j)) * ZA fam δ i (c j)) atTop (𝓝 D) →
    Tendsto (fun j => rat (fam.tr δ) i (c j)) atTop (𝓝 r) →
    ∃ a m : ℝ,
      Nonempty (Experiment d (weight (deficit n₀ (S.L i) M D) M (volume n₀ k)) a m) ∧
      Realized S δ i c r a m

/-- The upper exponent ν is fixed before choosing the cell. Only the
remaining constants may depend on the chosen cell. -/
def SmallCells {fam : CouplingFamily} (S : Disk fam) (n₀ M ν : ℝ) : Prop :=
  ∀ k : ℕ, ∃ d : Cell, d.k.ν ≤ ν ∧ Available S n₀ M k d

variable {fam : CouplingFamily} {S : Disk fam} {n₀ M M' ν η : ℝ}

theorem choose_cell (hn : 0 < n₀) (src : SmallCells S n₀ M ν) (hη : 0 < η) :
    ∃ (k : ℕ) (d : Cell) (q₀ : ℕ), Available S n₀ M k d ∧ Ready d q₀ ∧
      (d.k.ν + 1) * volume n₀ k ≤ η*n₀^4 := by
  obtain ⟨k, hk⟩ := XuGap.originalU05ShrinkCell851 n₀ ν (η*n₀^4) (by positivity)
  obtain ⟨d,hν,hs⟩ := src k
  obtain ⟨q₀,hq⟩ := cutoff_exists d
  exact ⟨k, d, q₀, hs, hq,
    (mul_le_mul_of_nonneg_right (add_le_add_right hν 1) (volume_nonneg n₀ k)).trans hk⟩

theorem shift_experiment {i k : ℕ} {d : Cell} {H a m : ℝ}
    (hn : 0 < n₀) (hm : M ≤ M')
    (E : Experiment d (weight (deficit n₀ (S.L i) M (Real.exp (-(S.L i^4 * H))))
      M (volume n₀ k)) a m) :
    Nonempty (Experiment d (weight (M' + H / n₀^4) M' (volume n₀ k)) a m) := by
  rw [physical_units hn (side_pos (fam := fam) fam.lo i)] at E
  exact enlarge_experiment E (Real.exp_pos _) (weight_mono hm (volume_nonneg n₀ k))

end ChargeCalibration

#print axioms ChargeCalibration.volume_nonneg
#print axioms ChargeCalibration.choose_cell
#print axioms ChargeCalibration.shift_experiment
