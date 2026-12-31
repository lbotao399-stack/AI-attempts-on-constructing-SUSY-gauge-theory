import FrameRotations.Exact
import FrameRotations.Shell

/-! One exactly equivariant approximation works for every part of the original frame, with the original limit bracket and powers. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
open LatticeGap.Xi
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T} {l : LabelRotations T}

theorem canonical (l : LabelRotations T) (h : F.Free3) (z : F.Sizes) (b : F.Shell) :
    ∃ H : Frame freeM T, H.c = F.c ∧ H.r = F.r ∧ Exact l H ∧ Near F H ∧
      H.Free3 ∧ H.Sizes ∧ H.Shell := by
  obtain ⟨H,hc,hr,e,d⟩ := coherent (of_limit l h.rot)
  have c : ∀ i, H.c i ≠ 0 := by rw [hc]; exact h.c_ne
  exact ⟨H,hc,hr,e,d,⟨c,limit_of_two e.tests,d.variations hc h,same_of_two e.tests⟩,
    d.sizes hr z,d.shell hr z b⟩

theorem exact_frame {P : Programme} (f : ShortDistanceFrame freeM P)
    (s : Selection P.R) (e : EnergyZero (P.limit s).T) (l : LabelRotations (P.limit s).T) :
    ∃ H : Frame freeM (P.limit s).T, Exact l H ∧ H.Free3 ∧ H.Sizes ∧ H.Shell := by
  obtain ⟨F,h,z,b⟩ := f s e l
  obtain ⟨H,_,_,q,_,a⟩ := canonical l h z b
  exact ⟨H,q,a⟩

end FrameRotations

#print axioms FrameRotations.canonical
#print axioms FrameRotations.exact_frame
