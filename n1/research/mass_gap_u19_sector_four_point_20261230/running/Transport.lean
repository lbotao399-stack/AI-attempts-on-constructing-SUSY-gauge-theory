import SectorRunning.Pairing
import SectorRunning.Geometric
import SectorFourth.Schedule

/-! Only mixture statements at the older fixed-ratio levels are needed. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}
variable {P : Programme} {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit

def Matched (M : Mixture) (S : Schwinger) : Prop :=
  ∃ a u : ℝ, 0 < a ∧ 0 < u ∧ u < 1 ∧
    ∀ (l : Levels) (k : ℕ), (∀ n, l.d false n = a * u ^ (n+k)) →
      (∀ n, l.d true n = a * u ^ (2*(n+k))) →
      ∃ Y : Family M, Y.l = l ∧ WickLimit Y S

theorem Matched.table {S : Schwinger} (h : Matched M S) : ∃ B : Batch M, Fits B S := by
  obtain ⟨a,u,ha,hu,hl,hf⟩ := h
  obtain ⟨l,k,h₁,h₂⟩ := Levels.of_geometric a u ha hu hl
  obtain ⟨Y,_,hY⟩ := hf l k h₁ h₂
  exact hY.smooth.batch

def Earlier (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → Matched (P.limit s) s.S

theorem Earlier.input (h : Earlier P) : RunningInput P := by
  intro s he
  obtain ⟨B,hB⟩ := (h s he).table
  exact ⟨B,(grid_iff_fits s B).mpr hB⟩

theorem Earlier.paired (h : Earlier P)
    (hn : Near P.tr (Xi.corrA P.R) (Xi.corrA R')) : Paired P R' :=
  (paired_iff hn).mp h.input

theorem earlier_and_schedule (ha : Approximation) (hp : TwoPoint) (hc : Products)
    (ht : P.Tie) (hf : P.FieldOperators) (hl : P.LorentzRestored)
    (hn : Near P.tr (Xi.corrA P.R) (Xi.corrA R'))
    (hu : Earlier P) (hv : SectorFourth.Schedule P R') : P.NonfreeSectors :=
  compared ha hp hc ht hf hl hn (hu.paired hn) hv.reference

#print axioms SectorRunning.Matched
#print axioms SectorRunning.Matched.table
#print axioms SectorRunning.Earlier
#print axioms SectorRunning.Earlier.input
#print axioms SectorRunning.Earlier.paired
#print axioms SectorRunning.earlier_and_schedule

end SectorRunning
end
