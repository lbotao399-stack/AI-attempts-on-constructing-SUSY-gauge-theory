import FrameRotations.Recover
import FrameRotations.Reverse
import FrameRotations.Preserve
import FrameRotations.Before

/-! Coordinate data can be tested with no supplied charge normalization. The two rotation matrices are independent of the theory, the level and the sequence. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
open LatticeGap.Xi
namespace FrameRotations

variable {T : Theory} {C : Coordinates T} {F : Frame freeM T}

def Tested (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ l : LabelRotations (P.limit s).T,
    ∃ C : Coordinates (P.limit s).T, Rotations l (measured C) ∧ Window C ∧
      (measured C).Sizes ∧ (measured C).Shell

theorem measured_sizes (h : F.Sizes) : (measured (forget F)).Sizes :=
  ⟨h.r_pos,h.top,h.up,h.down⟩

theorem read_back (l : LabelRotations T) (h : F.Free3) (u : F.Sizes) (v : F.Shell) :
    Rotations l (measured (forget F)) ∧ Window (forget F) ∧
      (measured (forget F)).Sizes ∧ (measured (forget F)).Shell :=
  ⟨of_limit l (F := F) h.rot,of_native h,measured_sizes u,v⟩

theorem tested_iff (P : Programme) : Tested P ↔ ShortDistanceFrame freeM P := by
  constructor
  · intro p s e l
    obtain ⟨C,h,w,z,b⟩ := p s e l
    exact ⟨measured C,w.free h,z,b⟩
  · intro f s e l
    obtain ⟨F,a,u,v⟩ := f s e l
    exact ⟨forget F,read_back l a u v⟩

theorem exact_tested {P : Programme} (h : Tested P)
    (s : Selection P.R) (e : EnergyZero (P.limit s).T) (l : LabelRotations (P.limit s).T) :
    ∃ C : Coordinates (P.limit s).T, Exact l (measured C) ∧ Window C ∧
      (measured C).Free3 ∧ (measured C).Sizes ∧ (measured C).Shell := by
  obtain ⟨H,q,f,u,v⟩ := exact_frame ((tested_iff P).mp h) s e l
  obtain ⟨r,t,y,z⟩ := read_back l f u v
  exact ⟨forget H,q,t,t.free r,y,z⟩

end FrameRotations

#print axioms FrameRotations.measured_sizes
#print axioms FrameRotations.read_back
#print axioms FrameRotations.tested_iff
#print axioms FrameRotations.exact_tested
