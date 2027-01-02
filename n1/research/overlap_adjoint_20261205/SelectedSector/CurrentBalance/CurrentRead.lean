import SelectedSector.PulseLimit
import SelectedSector.CurrentBound
import SelectedSector.WardRatio

/-! Register the compact current flux on the same AP and P prescriptions that supply its energy calibration. No energy variable is a field of this structure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open GoT LatticeGap.Xi LatticeDag.BoundsSplit
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

variable {D : Notes (fam.tr x)} {U : Fin 4 → TimeCurrent D} {θ : Label}
    {a m : ℝ} {Q : ℕ → FluxTest}

structure WardRead {fam : CouplingFamily} {x : ℝ} (D : Notes (fam.tr x))
    (i : ℕ) (c : ℕ → ℕ) where
  U : Fin 4 → TimeCurrent D
  θ : Label
  Q : ℕ → FluxTest
  M : ℕ → ℝ
  m : ℝ
  a : ℝ
  compare : traceComparison D θ i c
  ordinary : ∀ q, Tendsto (fun n => readFluxA U (Q q) i (c n)) atTop (𝓝 (M q))
  periodic : ∀ q, Tendsto (fun n => readFluxP U (Q q) i (c n)) atTop (𝓝 0)
  localized : Tendsto M atTop (𝓝 m)
  replace : wardResidual D U Q θ i c a

theorem WardRead.identify (L : WardRead D i c) (lim : LimitsAt S x i c H r e) :
    L.m = -(L.a*e) :=
  ward_ratio lim L.compare L.ordinary L.periodic L.localized L.replace

variable {u C : ℝ} (L : WardRead D i c)

structure CurrentRead (L : WardRead D i c) (u C : ℝ) where
  positive : 0 < u
  P : CurrentProfile
  test : CurrentTest P
  W : CurrentWindow P u C
  matchFlux : W.ward.flux = L.m
  matchSquare : test.reads positive i (L.U 0) c W.full

theorem CurrentRead.flux_bound (R : CurrentRead L u C) (hc : StrictMono c) (hC : 0 ≤ C)
    (hu : 2 ≤ u) (room : 4*u^5 ≤ (fam.tr x).side i) (rp : positivePlane D i) :
    L.m ≤ currentError C / u := by
  have p := CurrentTest.reads.positive R.test (L.U 0) hu room rp hc R.matchSquare
  exact R.matchFlux.symm.trans_le (R.W.sign hu hC p)

theorem CurrentRead.energy_bound (R : CurrentRead L u C) (hc : StrictMono c) (hC : 0 ≤ C)
    (hu : 2 ≤ u) (room : 4*u^5 ≤ (fam.tr x).side i) (rp : positivePlane D i)
    (lim : LimitsAt S x i c H r e) {B : ℝ} (hb : 0 ≤ B) (margin : 1 ≤ B*L.a) :
    -e ≤ B*currentError C / u := by
  have b := mul_le_mul_of_nonneg_left (CurrentRead.flux_bound L R hc hC hu room rp) hb
  rw [L.identify lim,←mul_div_assoc] at b
  rcases le_total 0 e with he|he
  · exact (neg_nonpos.mpr he).trans (div_nonneg
      (mul_nonneg hb (currentError_nonneg hC)) R.positive.le)
  · linarith only [b,mul_le_mul_of_nonpos_right margin he]

#print axioms XuGap.SelectedSector.WardRead
#print axioms XuGap.SelectedSector.WardRead.identify
#print axioms XuGap.SelectedSector.CurrentRead
#print axioms XuGap.SelectedSector.CurrentRead.flux_bound
#print axioms XuGap.SelectedSector.CurrentRead.energy_bound
end XuGap.SelectedSector
