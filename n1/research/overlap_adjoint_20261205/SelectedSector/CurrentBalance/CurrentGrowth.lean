import SelectedSector.CurrentSample

/-! Select the small cell before the box, the coupling and the cutoff sequence. Only the two vacuum limits are inputs to the measurements. The energy limit is used afterwards. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

def measuredCells (S : Disk fam) (D : ∀ x, Notes (fam.tr x)) (l : ℕ) (M : ℝ) : Prop :=
  ∃ᶠ q in atTop, ∃ t : ℕ, ∃ K C G T : ℝ, 1 ≤ K ∧ 0 < G ∧ 1 ≤ T ∧
    ∀ i, ∀ x ∈ Ioo fam.lo fam.hi, ∀ c, StrictMono c → ∀ H r, 0 < r →
      Tendsto (fun j => Real.exp (-S.w x i (c j)) * ZA fam x i (c j)) atTop
        (𝓝 (Real.exp (-(S.L i^4*H)))) →
      Tendsto (fun j => ratio ((fam.tr x).size i (c j)) ((fam.tr x).β i (c j))) atTop (𝓝 r) →
      ∀ n : ℕ, T*cellFactor q H M < (((3:ℝ)^l)^2)^n →
        (((3:ℝ)^l)^2)^n ≤ ((3:ℝ)^l)^2*T*cellFactor q H M →
        ∃ b : ℕ → ℕ, StrictMono b ∧ Nonempty
          (CurrentSample S (D x) i q t n (c ∘ b) (3^l) K C G)

theorem cell_exponent {q : ℕ} {M η : ℝ} (rate : 2*smallSide q^4 ≤ η)
    (low : 0 ≤ H+M) : (cellFactor q H M)^2 ≤ Real.exp (η*(M+1)) * Real.exp (η*H) := by
  rw [cellFactor,←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right rate (show 0 ≤ H+M+1 by linarith)]

theorem energy_growth_of_currents {D : ∀ x, Notes (fam.tr x)} {j l : ℕ} {M : ℝ}
    (mesh : Lattices fam j l) (hm : 0 ≤ M) (floor : lowerDeficit S M)
    (source : measuredCells S D l M) : EnergyGrowth S := by
  intro η hη
  obtain ⟨q,⟨t,K,C,G,T,hk,hg,ht,src⟩,rate⟩ :=
    (source.and_eventually (smallSide_eventually hη)).exists
  obtain ⟨b,hb,sz⟩ := cell_test_size q t
  have hL : 3 ≤ (3:ℝ)^l := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) (show 1 ≤ l from mesh.pos)
  let A := G*((3:ℝ)^l)^2*T*(4*C^2*b^2*(K+1))
  refine ⟨A*Real.exp (η*(M+1)),fun i x hx c hc H r e lim => ?_⟩
  have low := floor i x hx c H r e lim
  obtain ⟨n,hn,hi⟩ := probe_level hL ht (cellFactor_one low q)
  obtain ⟨d,hd,⟨P⟩⟩ := src i x hx c hc H r lim.pos lim.vacuum lim.ratio n hn hi
  have h := P.growth mesh (hc.comp hd) (limits_thin lim hd) hm low hb sz hi ht
  rw [mul_assoc A]
  exact h.trans (mul_le_mul_of_nonneg_left (cell_exponent rate low) (by positivity))

#print axioms XuGap.SelectedSector.measuredCells
#print axioms XuGap.SelectedSector.cell_exponent
#print axioms XuGap.SelectedSector.energy_growth_of_currents
end XuGap.SelectedSector
