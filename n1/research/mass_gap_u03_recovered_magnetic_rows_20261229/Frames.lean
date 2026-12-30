import Recovered.Bands

/-! Select a single ordered reading on each prescribed field. Its existence follows from the bands. -/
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
open Module Submodule

structure Frame {n : ℕ} [NeZero n] {A : Config n} {B : ℝ} (Y : Band A B) where
  m : ℕ
  T : Reading Y m
  order : Ordered T

def pairFrame (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) (k : ℕ) :
    Frame (pairBand t z q k) := by
  apply Classical.choice
  obtain ⟨m,T,⟨o⟩⟩ := native_frames p.p.le (p.loops S.n U q) t.pair.admitScale.large.2.1
    (magnetic z t.late q) t.pair.admitScale.large.1 q k
  exact ⟨⟨m,T,o⟩⟩

theorem flat_check (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) :
    FlatControl (flatBand t z h k) vacuumD :=
  flat_control t.empty.large vacuum_path h vacuumD_pos.le (vacuum_loops (S:=S) h) _

def flatFrame (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) :
    Frame (flatBand t z h k) := by
  apply Classical.choice
  have l := loss_ready t.empty.sign
  have y := vacuumD_pos
  have c := native_commute (occupied_real (by positivity)
    (vacuum_loops (S:=S) h) (lt_of_le_of_lt l (by norm_num : (1:ℝ)/2 < 1)) k)
  obtain ⟨m,T,⟨o⟩⟩ := reading_exists (flatBand t z h k)
    (flat_inj (d:=flatBand t z h k) (flat_check t z h k).floor) c
  exact ⟨⟨m,T,o⟩⟩

theorem flat_full (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) (k : ℕ) :
    let f := flatFrame t z h k
    f.m = 6*S.n^4 ∧ f.T.D.det = (f.T.D.det.re:ℂ) ∧ flatVolume S.n ≤ f.T.D.det.re :=
  flat_ordered (flat_check t z h k).floor (flatFrame t z h k).order

#print axioms XuGap.MagneticGrid.Recovered.Frame
#print axioms XuGap.MagneticGrid.Recovered.pairFrame
#print axioms XuGap.MagneticGrid.Recovered.flat_check
#print axioms XuGap.MagneticGrid.Recovered.flatFrame
#print axioms XuGap.MagneticGrid.Recovered.flat_full

end XuGap.MagneticGrid.Recovered
end
