import SelectedSector.RawDerivative
import SelectedSector.TimeWords

/-! The integrated trace has constant test one, so only the empty external derivative survives. Its common scalar cancels in the difference. Both lattices have the same spacing, size and bare coupling. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open GoT LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

def traceA (D : Notes tr) (θ : Label) (i N : ℕ) :=
  (LatticeGap.expect (tr.β i N) 0 fun U : Config (tr.size i N) =>
    ∑ y, (tr.a N ^ 4 : ℂ) •
      polyAt (tr.a N) U y (D.R.ren i N θ [])).re

def traceP (D : Notes tr) (θ : Label) (i N : ℕ) :=
  (Magnetic.expect (tr.β i N) 0 fun U : Config (tr.size i N) =>
    ∑ y : Site (tr.size i N), (tr.a N ^ 4 : ℂ) •
      Magnetic.polyAt (tr.a N) U (Magnetic.embed y) (D.R.ren i N θ [])).re

def periodicMark (D : Notes tr) (i N : ℕ) (p : Mark) (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  (∑ y : Site (tr.size i N), (tr.a N ^ 4 : ℂ) •
    (D.R.ren i N p.1).sum fun γ Q =>
      profile γ p.2 (tr.pos i N y) • Magnetic.polyAt (tr.a N) U (Magnetic.embed y) Q)
    - algebraMap ℂ _ (D.z i N p.1 p.2)

def periodicWord (D : Notes tr) (i N : ℕ) (w : Word) :=
  Magnetic.expect (tr.β i N) 0 fun U => (w.map fun p => periodicMark D i N p U).prod

def weightedDifference (tr : Trajectory) (i N : ℕ) (A P : ℝ) :=
  ratio (tr.size i N) (tr.β i N)*(P-A)

theorem common_offset (tr : Trajectory) (i N : ℕ) (A P d : ℝ) :
    weightedDifference tr i N (A+d) (P+d) = weightedDifference tr i N A P := by
  rw [weightedDifference,add_sub_add_right_eq_sub]
  rfl

theorem bare_difference (fam : CouplingFamily) (x : ℝ) (i N : ℕ) :
    let tr := fam.tr x
    weightedDifference tr i N (plaquetteMeanA tr i N) (plaquetteMeanP tr i N) =
      ratio (tr.size i N) (tr.β i N) *
      (4*(Real.pi^2/3)*tr.side i^4*energy tr i N) := by
  intro tr
  have h : 0 < tr.side i := side_pos _ _
  rw [weightedDifference,energy,raw_derivative]
  congr 1
  field_simp
  ring

#print axioms XuGap.SelectedSector.traceA
#print axioms XuGap.SelectedSector.traceP
#print axioms XuGap.SelectedSector.periodicMark
#print axioms XuGap.SelectedSector.periodicWord
#print axioms XuGap.SelectedSector.weightedDifference
#print axioms XuGap.SelectedSector.common_offset
#print axioms XuGap.SelectedSector.bare_difference
end XuGap.SelectedSector
