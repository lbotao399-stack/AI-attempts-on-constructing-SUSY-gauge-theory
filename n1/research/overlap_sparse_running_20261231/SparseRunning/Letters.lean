import Recon.Proof.Sorted
import Recon.Proof.TableTools

/-! At total weight six, each of the two letters is one of four undifferentiated spinor components. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab

namespace SparseRunning

def basic : Fin 4 → Ty := ![ty 0 1 0 0 0, ty 0 0 1 0 0, ty 1 0 0 1 0, ty 1 0 0 0 1]

theorem vector_two (f : Fin 2 → ℕ) : f = ![f 0, f 1] := by
  ext i
  fin_cases i <;> rfl

theorem classify (a : Ty) (p : (a.nm 0).Good) (q : (a.nm 0).wt ≤ 3) :
    ∃ j : Fin 4, basic j = a := by
  change a.Good at p
  change a.wt ≤ 3 at q
  rw [Ty.good_iff] at p
  rw [Ty.wt_eq] at q
  obtain ⟨t,l,r⟩ := a
  dsimp only at p q
  fin_cases t
  · change (l 0 + l 1 : ℤ) - (r 0 + r 1) = 1 at p
    rcases (show l 0 = 1 ∨ l 1 = 1 by omega) with h|h
    · refine ⟨0,?_⟩
      conv_rhs => rw [vector_two l, vector_two r]
      rw [h,show l 1 = 0 by omega,show r 0 = 0 by omega,show r 1 = 0 by omega]
      rfl
    · refine ⟨1,?_⟩
      conv_rhs => rw [vector_two l, vector_two r]
      rw [show l 0 = 0 by omega,h,show r 0 = 0 by omega,show r 1 = 0 by omega]
      rfl
  · change (l 0 + l 1 : ℤ) - (r 0 + r 1) = -1 at p
    rcases (show r 0 = 1 ∨ r 1 = 1 by omega) with h|h
    · refine ⟨2,?_⟩
      conv_rhs => rw [vector_two l, vector_two r]
      rw [show l 0 = 0 by omega,show l 1 = 0 by omega,h,show r 1 = 0 by omega]
      rfl
    · refine ⟨3,?_⟩
      conv_rhs => rw [vector_two l, vector_two r]
      rw [show l 0 = 0 by omega,show l 1 = 0 by omega,show r 0 = 0 by omega,h]
      rfl
  · norm_num at p
    omega
  · norm_num at p
    omega

theorem basic_odd (a : Fin 4) (c : Fin 3) :
    ∃ w : Lett, ((basic a).nm c).letter = od w := by
  fin_cases a <;> exact ⟨_,rfl⟩

end SparseRunning

#print axioms SparseRunning.vector_two
#print axioms SparseRunning.classify
#print axioms SparseRunning.basic_odd
