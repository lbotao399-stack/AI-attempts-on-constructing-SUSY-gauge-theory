import SectorGap.BufferShift
import SectorGap.AllLower

/-!
# Restricting estimates to the original physical family

An upper bound on the larger disk suffices. On the smaller disk only
the proposed new normalization needs a witness. In particular we do
not assume that the selected witness is in the smaller disk.
-/

noncomputable section
open Metric Set LatticeGap LatticeDag LatticeDag.Energy
namespace SectorGap.BareRunning.Schedule
open ZeroGrid Subtraction

variable (s : Schedule)

theorem inside_buffer : s.family.I ⊆ s.buffer.family.I := by
  refine Icc_subset_Icc le_rfl ?_
  change 2*s.cost ≤ 2*s.buffer.cost
  rw [s.width]
  linarith [s.cost_pos]

theorem inside_radius : s.drive.R ≤ s.buffer.drive.R := by
  change 16*s.cost ≤ 16*s.buffer.cost
  rw [s.width]
  linarith [s.cost_pos]

variable {s : Schedule}

def narrow (S : Disk s.buffer.family) (R : ℝ) (hi : s.family.hi ≤ R/8) :
    Disk s.family where
  R := R
  pos := by have h : 0 < s.family.hi := s.family.lt; linarith
  lo := le_rfl
  hi := hi
  w := S.w
  F := S.F
  FP := S.FP
  b := S.b
  F_eq i N x hx := S.F_eq i N x (s.inside_buffer hx)
  FP_eq i N x hx := S.FP_eq i N x (s.inside_buffer hx)
  b_eq i N x hx := S.b_eq i N x (s.inside_buffer hx)

theorem restrict_upper {S : Disk s.buffer.family} (u : Upper S)
    {R : ℝ} (hi : s.family.hi ≤ R/8) (rad : R ≤ S.R) :
    Upper (narrow S R hi) := by
  obtain ⟨⟨W,d,e⟩,B,h⟩ := u
  have sub : ball (0:ℂ) R ⊆ ball 0 S.R := ball_subset_ball rad
  exact ⟨⟨W,fun i N => (d i N).mono sub, fun i N x hx => e i N x (s.inside_buffer hx)⟩,
    B,fun i N => ⟨(h i N).1.mono sub,fun z hz => (h i N).2 z (sub hz)⟩⟩

theorem restrict_lower {S : Disk s.buffer.family} (u : Upper S) {x : ℝ} (hx : x ∈ s.family.I)
    {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}
    (lower : BoundsSplit.VacuumLower (tr := (s.buffer.family.tr x).sub p c hp hc)
      (fun i N => S.w x (p i) (c N))) (T : Disk s.family) (rad : T.R ≤ S.R) (a : Ordinary T) :
    BoundsSplit.VacuumLower (tr := (s.family.tr x).sub p c hp hc)
      (fun i N => T.w x (p i) (c N)) := by
  obtain ⟨C,t⟩ := a.one_side (restrict_upper u T.hi rad) rfl
  exact lower_of_above (C := C) (fun i N => t (p i) (c N) x hx) lower

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.inside_buffer
#print axioms SectorGap.BareRunning.Schedule.inside_radius
#print axioms SectorGap.BareRunning.Schedule.restrict_upper
#print axioms SectorGap.BareRunning.Schedule.restrict_lower
