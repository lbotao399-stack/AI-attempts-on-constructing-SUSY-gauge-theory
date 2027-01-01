import ChargeCalibration.Ensembles

namespace ChargeCalibration
open Filter Topology LatticeGap LatticeDag.Energy

noncomputable def sample (tr : Trajectory) (i N : ℕ) :=
  bracket (tr.size i N) (tr.β i N)

theorem positive_plain (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) :
    0 < plainValue ((fam.tr δ).size i N) ((fam.tr δ).β i N) :=
  (ZA_eq fam δ i N).1.trans_eq (ZA_eq fam δ i N).2

theorem finite_energy (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) :
    energy (fam.tr δ) i N =
      3 / (4 * Real.pi^2) *
        (sample (fam.tr δ) i N / ratio ((fam.tr δ).size i N) ((fam.tr δ).β i N)) /
        (fam.tr δ).side i ^ 4 := by
  rw [energy, logDeriv, Pi.div_apply, (ratio_derivative _ _
    (positive_plain fam δ i N).ne').deriv, neg_div, neg_mul_neg]
  rfl

/-- LimitsAt fixes the limit along every refinement of the cutoff
sequence. It suffices to identify the action insertion on one refinement. -/
theorem energy_from_sample {fam : CouplingFamily} {S : Disk fam} {δ H r e D : ℝ}
    {i : ℕ} {c j : ℕ → ℕ} (h : LimitsAt S δ i c H r e) (hj : StrictMono j)
    (hB : Tendsto (fun l => sample (fam.tr δ) i (c (j l))) atTop (𝓝 D)) :
    e = 3 / (4 * Real.pi^2) * (D / r) / (S.L i)^4 := by
  have hr := h.ratio.comp hj.tendsto_atTop
  have he := h.energy.comp hj.tendsto_atTop
  have hb := ((hB.div hr h.pos.ne').const_mul (3 / (4 * Real.pi^2))).div_const
    ((fam.tr δ).side i ^ 4)
  rw [Disk.L, fam.side_common fam.lo δ]
  apply tendsto_nhds_unique he
  exact hb.congr fun l => (finite_energy fam δ i (c (j l))).symm

end ChargeCalibration

#print axioms ChargeCalibration.positive_plain
#print axioms ChargeCalibration.finite_energy
#print axioms ChargeCalibration.energy_from_sample
