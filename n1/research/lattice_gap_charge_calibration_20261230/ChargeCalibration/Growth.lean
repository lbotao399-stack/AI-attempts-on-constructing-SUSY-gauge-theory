import ChargeCalibration.Source

namespace ChargeCalibration
open Set LatticeGap LatticeDag.Energy

noncomputable def constant (d : Cell) (q₀ : ℕ) (n₀ M η : ℝ) :=
  allowance d q₀ M (η*n₀^4) * Real.exp (M*(η*n₀^4))

variable {fam : CouplingFamily} {S : Disk fam} {n₀ M B ν : ℝ}

theorem constant_nonneg (d : Cell) (q₀ : ℕ) (n₀ M η : ℝ) :
    0 ≤ constant d q₀ n₀ M η :=
  mul_nonneg (allowance_nonneg _ _ _ _) (Real.exp_pos _).le

theorem one_box {η M' : ℝ} {d : Cell} {k q₀ : ℕ}
    (hn : 0 < n₀) (hu : Upper S B) (hv : CouplingRate S)
    (hM : M ≤ M') (hB : B / n₀^4 ≤ M') (hM' : 0 ≤ M')
    (hs : Available S n₀ M k d) (hq : Ready d q₀)
    (hη : (d.k.ν+1) * volume n₀ k ≤ η*n₀^4)
    {i : ℕ} {δ H r e : ℝ} {c : ℕ → ℕ} (hδ : δ ∈ Ioo fam.lo fam.hi)
    (hc : StrictMono c) (h : LimitsAt S δ i c H r e) :
    |e| ≤ constant d q₀ n₀ M' η * Real.exp (η*H) := by
  have hh := shifted_nonneg hn hB (deficit_floor hu (Ioo_subset_Icc_self hδ) h)
  obtain ⟨a, m, ⟨E⟩, hx⟩ := hs i δ hδ c hc _ r (Real.exp_pos _) h.pos h.vacuum h.ratio
  obtain ⟨E'⟩ := shift_experiment (S := S) (i := i) hn hM E
  obtain ⟨ha, he⟩ := cell_bound hq hh hM' (volume_nonneg n₀ k) hη E'
  rw [energy_eq hv hδ h ha hx, constant, mul_assoc, ← recover_exponent M' H η hn]
  exact he

/-- Reduction using only a uniform upper bound for the real AP integrals. -/
theorem growth_of_upper (hn : 0 < n₀) (hu : Upper S B) (hv : CouplingRate S)
    (src : SmallCells S n₀ M ν) : EnergyGrowth S := by
  intro η hη
  obtain ⟨k, d, q₀, hs, hq, hk⟩ := choose_cell hn src hη
  let M' := max 0 (max M (B / n₀^4))
  have hm : M ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B / n₀^4 ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨constant d q₀ n₀ M' η, ?_⟩
  intro i δ hδ c hc H r e h
  exact one_box hn hu hv hm hb (le_max_left _ _) hs hq hk hδ hc h

/-- The original DAG type, retaining two sibling inputs and making the
remaining physical obligations explicit. -/
theorem energyGrowth (hn : 0 < n₀) (hb : PartitionBound S) (hv : CouplingRate S)
    (src : SmallCells S n₀ M ν) : LatticeDag.Energy.EnergyGrowth S := by
  obtain ⟨_, hu⟩ := upper_exists hb
  exact growth_of_upper hn hu hv src

end ChargeCalibration

#print axioms ChargeCalibration.constant_nonneg
#print axioms ChargeCalibration.one_box
#print axioms ChargeCalibration.growth_of_upper
#print axioms ChargeCalibration.energyGrowth
