import NativeFlow.Slots

/-! On the bare stencils of Fields (4), inversion and charge are equivalent. Exact word weight is essential here. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

open Recon.Quarter WeightTurn
variable {F : Terminal} {d : ℕ}

def levelWords (F : Terminal) (d : ℕ) :=
  ∀ n, 0 < n → n ≤ d → ∀ v, piece n (F n v) = F n v

def reflected (F : Terminal) (d : ℕ) :=
  ∀ n, 0 < n → n ≤ d → ∀ v,
    F n (send n (liftAll (takeLabel n v))) = inversion (F n v)

theorem reflection_iff (u : levelWords F d) :
    reflected F d ↔ spinTest F d := by
  unfold reflected spinTest
  refine forall_congr' fun n => forall_congr' fun p =>
    forall_congr' fun b => forall_congr' fun v => ?_
  have a := grade n (F n v)
  rw [u n p b v] at a
  rw [(homogeneous n v).character,map_smul,map_smul,a]
  exact (smul_right_injective LatticeGap.Raw (pow_ne_zero n Complex.I_ne_zero)).eq_iff

theorem dims {d : ℕ} (h : levelWords F d)
    (k : ∀ n, 0 < n → n ≤ d → ∀ v, F n v ∈ LatticeGap.polyDim d) :
    degreeTest F d := by
  intro n p a v
  have b := k n p a v
  refine ⟨?_,b.2⟩
  rw [← h n p a v]
  have g := b.1
  generalize F n v = x at g ⊢
  induction g using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ e f => rw [map_add]; exact add_mem e f
  | smul c y _ e => rw [map_smul]; exact Submodule.smul_mem _ _ e
  | mem y e =>
    obtain ⟨l,nl,_,rfl⟩ := e
    rw [piece_word]
    split
    · next m => exact Submodule.subset_span ⟨l,nl,m.le,rfl⟩
    · exact zero_mem _

end NativeFlow

#print axioms NativeFlow.reflection_iff
#print axioms NativeFlow.dims
