import SelectedSector.CurrentSample
import SelectedSector.CurrentSign

/-! Read the compact Ward flux on the same chosen plateau as in the growth test. A constant sequence of probes is sufficient. This uses the residual on that plateau, separately from the cutoff limit of its ordinary value. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

variable {D : Notes (fam.tr x)} {K M C G L T b : ℝ} {q t n : ℕ}
    (P : CurrentSample S D i q t n c L K C G)

def CurrentSample.fixedWard (m : ℝ)
    (ord : Tendsto (fun j => readFluxA P.U (cellFlux q) i (c j)) atTop (𝓝 m)) :
    WardRead D i c where
  U := P.U
  θ := P.θ
  Q := fun _ => cellFlux q
  M := fun _ => m
  m := m
  a := P.a
  compare := P.trace
  ordinary _ := ord
  periodic _ := P.periodic
  localized := tendsto_const_nhds
  replace ε he := (Eventually.of_forall fun _ => P.replace ε he).frequently

structure PulseSample (P : CurrentSample S D i q t n c L K C G) (b : ℝ) where
  plane : positivePlane D i
  positive : 0 < currentScale i
  profile : CurrentProfile
  test : CurrentTest profile
  window : CurrentWindow profile (currentScale i) b
  square : test.reads positive i (P.U 0) c window.full
  ordinary : Tendsto (fun j => readFluxA P.U (cellFlux q) i (c j)) atTop (𝓝 window.ward.flux)

def PulseSample.read (w : PulseSample P b) :
    CurrentRead (P.fixedWard w.window.ward.flux w.ordinary) (currentScale i) b :=
  ⟨w.positive,w.profile,w.test,w.window,rfl,w.square⟩

theorem pulse_sample_at {d : ℕ → ℕ}
    (P : CurrentSample S D i q t n (c ∘ d) L K C G) (w : PulseSample P b)
    (hd : StrictMono d) :
    currentAt D i c (G*(L^2)^n) b :=
  ⟨w.plane,d,hd,P.fixedWard w.window.ward.flux w.ordinary,
    P.calibration.fixed,⟨w.read P⟩⟩

#print axioms XuGap.SelectedSector.CurrentSample.fixedWard
#print axioms XuGap.SelectedSector.PulseSample
#print axioms XuGap.SelectedSector.PulseSample.read
#print axioms XuGap.SelectedSector.pulse_sample_at
end XuGap.SelectedSector
