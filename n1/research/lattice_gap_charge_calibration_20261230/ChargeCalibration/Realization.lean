import ChargeCalibration.LatticeTrace
import ChargeCalibration.Stress

namespace ChargeCalibration
open Filter Topology LatticeGap LatticeDag.Energy

/-- Stress and the trace expansion along one refinement, with the same
matrix and the same current normalization. -/
def Realized {fam : CouplingFamily} (S : Disk fam) (δ : ℝ) (i : ℕ)
    (c : ℕ → ℕ) (r a m : ℝ) : Prop :=
  ∃ (j : ℕ → ℕ) (Θ : Stress), StrictMono j ∧
    ContactLimit a m r (S.L i ^ 4) Θ ∧
    Nonempty (LatticeTrace fam δ i (c ∘ j) Θ)

theorem cancel_units {D r V a m : ℝ} (hr : 0 < r) (hV : 0 < V)
    (hd : D = 4 * r * (-m/a) * V) :
    3 / (4 * Real.pi^2) * (slopeFactor * D / r) / V = -m/a := by
  have hp := Real.pi_pos
  rw [hd, slopeFactor]
  generalize -m/a = u
  field_simp
  ring

/-- Derive the identity at the level of the actual bare log derivative.
No identity or bound on e occurs in Realized. -/
theorem energy_eq {fam : CouplingFamily} {S : Disk fam} {δ H r e a m : ℝ}
    {i : ℕ} {c : ℕ → ℕ} (hv : CouplingRate S) (hδ : δ ∈ Set.Ioo fam.lo fam.hi)
    (h : LimitsAt S δ i c H r e) (ha : 0 < a) (hx : Realized S δ i c r a m) :
    e = -m/a := by
  obtain ⟨j, Θ, hj, hc, ⟨ht⟩⟩ := hx
  obtain ⟨hw⟩ := trace_of_lattice ht
  have hB := sample_limit hv hδ (r := r) (h.ratio.comp hj.tendsto_atTop) hw
  have hV : 0 < S.L i ^ 4 := pow_pos (side_pos (fam := fam) fam.lo i) _
  exact (energy_from_sample h hj hB).trans
    (cancel_units h.pos hV (stress_values hc ha).2)

end ChargeCalibration

#print axioms ChargeCalibration.cancel_units
#print axioms ChargeCalibration.energy_eq
