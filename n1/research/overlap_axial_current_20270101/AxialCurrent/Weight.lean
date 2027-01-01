import Recon.Proof.FreeFacts

/-! At doubled level seven weight (2,1) has one possible monomial. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
namespace AxialCurrent

set_option maxRecDepth 6000

def high := Tab.tw 1 2 (mo 0 0 0 1) (mo 0 2 0 0)

theorem entries : L2 7 1 (· == 2) = [((1,0,0,0,1),2,0,2,0,0)] := by decide +kernel

theorem expand {x : Alg} (h : x ∈ Low 7) (hr : RW 1 x) (hl : LW 2 x) :
    ∃ a : ℂ, x = a • high := by
  let M : Submodule ℂ Alg :=
    { carrier := {y | ∃ a : ℂ, y = a • high}
      zero_mem' := ⟨0,zero_smul _ _ |>.symm⟩
      add_mem' := by
        rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a+b,(add_smul ..).symm⟩
      smul_mem' := by
        rintro r x ⟨a,rfl⟩
        exact ⟨r*a,(smul_smul ..)⟩ }
  refine table_lw (M := M) sorted (by decide) h hr hl ?_ ?_
  · rw [entries]
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨1, by rw [one_smul]; exact two_ty ..⟩
  · rw [show L3 7 1 (· == 2) = [] by decide +kernel]
    simp

end AxialCurrent

#print axioms AxialCurrent.entries
#print axioms AxialCurrent.expand
