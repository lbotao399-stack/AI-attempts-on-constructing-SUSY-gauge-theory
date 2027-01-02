import SelectedSector.CellWard
import SelectedSector.ProbeLevel

/-! The current in the Ward residual, the current on the filled cell and the current tested against the bilinear are identical. No terminal energy or inverse charge bound is supplied. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

structure CurrentSample {fam : CouplingFamily} (S : Disk fam) {x : ℝ}
    (D : Notes (fam.tr x)) (i q t n : ℕ) (c : ℕ → ℕ) (L K C G : ℝ) where
  U : Fin 4 → TimeCurrent D
  θ : Label
  a : ℝ
  physical : SmallCell S D i q c K
  fields : physical.supports U t
  weights : currentWeights U C
  trace : traceComparison D θ i c
  periodic : Tendsto (fun j => readFluxP U (cellFlux q) i (c j)) atTop (𝓝 0)
  replace : cellResidual D U q θ i c a
  calibration : Calibrated U i c L G a n

variable {j l q t n : ℕ} {D : Notes (fam.tr x)} {K M C G L T b : ℝ}

theorem CurrentSample.growth (P : CurrentSample S D i q t n c L K C G)
    (mesh : Lattices fam j l) (hc : StrictMono c) (lim : LimitsAt S x i c H r e)
    (hm : 0 ≤ M) (hb : 0 ≤ H+M) (hp : 0 < b) (sz : testSize q t b)
    (hi : (L^2)^n ≤ L^2*T*cellFactor q H M) (ht : 1 ≤ T) :
    |e| ≤ (G*L^2*T*(4*C^2*b^2*(K+1))) * (cellFactor q H M)^2 := by
  have cal := P.calibration.bound hi
  have h := cell_ward_bound lim P.trace P.periodic P.replace
    (P.physical.reading mesh hc lim hm hb P.fields P.weights hp sz)
  have hg := P.calibration.chain.cost
  have hf := cellFactor_one hb q
  have hs : 0 < G*L^2*T*cellFactor q H M := by
    have hl := P.calibration.chain.ratio
    have lpos : 0 < L := by linarith
    positivity
  have ha := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one cal) hs.le
  rw [abs_mul,abs_of_pos ha] at h
  have h1 := mul_le_mul_of_nonneg_left h hs.le
  have h2 := mul_le_mul_of_nonneg_right cal (abs_nonneg e)
  linarith only [h1,h2]

#print axioms XuGap.SelectedSector.CurrentSample
#print axioms XuGap.SelectedSector.CurrentSample.growth
end XuGap.SelectedSector
