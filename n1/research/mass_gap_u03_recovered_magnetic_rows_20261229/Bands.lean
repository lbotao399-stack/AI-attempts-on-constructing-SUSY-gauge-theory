import Recovered.Scale

/-! Both bands are obtained from the unaltered physical rows on the same tower. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}

def pairBand (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) (k : ℕ) :
    Band U t.pair.terminal.B :=
  sampledBand k p.p.le (p.loops _ U q) t.pair.admitScale.large.2.1
    (magnetic z t.late q)

def flatBand (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) :
    Band V (vacuumB (budgetPrice d) 1) :=
  sampledBand k vacuumD_pos.le (vacuum_loops (S:=S) h) t.empty.sign
    (vacuum z t.late t.empty.large.1 h)

theorem pair_band (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) (k : ℕ) :
    (pairBand t z q k).A = projectionPrice ∧
    (pairBand t z q k).F = physicalGraph k U (z.rows.read U) ∧
    (pairBand t z q k).H = positive k U ∧
    (pairBand t z q k).C₀ = graphC (positive k U) (z.rows.read U) := by
  have u := t.pair.admitScale.large.2.1
  obtain ⟨x,y,j⟩ := terminal_equal (K:=z.rows.read U) k p.p.le (p.loops _ U q) u
  exact ⟨rfl,(terminal_graph k p.p.le (p.loops _ U q) u (magnetic z t.late q)).symm.trans j,x,y⟩

theorem flat_band (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) :
    (flatBand t z h k).F = physicalGraph k V (z.rows.read V) ∧
    (flatBand t z h k).H = positive k V ∧
    (flatBand t z h k).C₀ = graphC (positive k V) (z.rows.read V) := by
  have g := vacuum_loops (S:=S) h
  obtain ⟨x,y,j⟩ := terminal_equal (K:=z.rows.read V) k vacuumD_pos.le g t.empty.sign
  exact ⟨(terminal_graph k vacuumD_pos.le g t.empty.sign
    (vacuum z t.late t.empty.large.1 h)).symm.trans j,x,y⟩

#print axioms XuGap.MagneticGrid.Recovered.pairBand
#print axioms XuGap.MagneticGrid.Recovered.flatBand
#print axioms XuGap.MagneticGrid.Recovered.pair_band
#print axioms XuGap.MagneticGrid.Recovered.flat_band

end XuGap.MagneticGrid.Recovered
end
