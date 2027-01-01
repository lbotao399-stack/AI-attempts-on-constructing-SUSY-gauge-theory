import NativeDelay.Words
import WeightTurn.Detected

/-! The square of the original curvature component produces nonzero labels of unbounded weight, detected by one radial free field. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open WeightTurn
open LatticeGap (word wordWeight polyDim Factor rawDim classicalZero labelsUpTo_le Smooth turn)
open LatticeDag.Symmetry (word_append)
open Recon.Quarter
variable {d i N : ℕ} {tr : Trajectory} {D : Renormalization tr} {v : Label}

def layer (d : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, l ≠ [] ∧ wordWeight l = d ∧ P = word l}

theorem layer.grade {P : Raw} (p : P ∈ layer d) : piece d P = P := by
  induction p using Submodule.span_induction with
  | mem P h =>
    obtain ⟨l,_,k,rfl⟩ := h
    simp [piece_word,k]
  | zero => exact map_zero _
  | add _ _ _ _ p q => rw [map_add,p,q]
  | smul _ _ _ p => rw [map_smul,p]

theorem layer.raw {P : Raw} (p : P ∈ layer d) : P ∈ rawDim d := by
  apply Submodule.span_mono _ p
  rintro Q ⟨l,a,k,rfl⟩
  exact ⟨l,a,k.le,rfl⟩

theorem layer.step {P : Raw} (p : P ∈ layer d) : P * face ∈ layer (d+8) := by
  induction p using Submodule.span_induction with
  | mem P h =>
    obtain ⟨l,_,k,rfl⟩ := h
    rw [face,Finset.mul_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← word_append]
    refine Submodule.subset_span ⟨_,by simp,?_,rfl⟩
    simp [wordWeight,LatticeGap.Letter.weight] at k ⊢
    omega
  | zero => rw [zero_mul];exact zero_mem _
  | add _ _ _ _ p q => rw [add_mul];exact add_mem p q
  | smul c _ _ p => rw [smul_mul_assoc];exact Submodule.smul_mem _ c p

theorem face_layer (j : ℕ) : face ^ (j+1) ∈ layer (8*(j+1)) := by
  induction j with
  | zero =>
    rw [pow_one,Nat.mul_one]
    refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨_,by simp,?_,rfl⟩
    simp [wordWeight,LatticeGap.Letter.weight]
  | succ j e =>
    rw [pow_succ,show 8*(j.succ+1) = 8*(j+1)+8 by omega]
    exact layer.step e

theorem face_dim (j : ℕ) : face ^ (j+1) ∈ polyDim (8*(j+1)) :=
  ⟨layer.raw (face_layer j),fun u => by rw [map_pow,in_eight.2 u]⟩

end NativeDelay

#print axioms NativeDelay.layer.grade
#print axioms NativeDelay.layer.raw
#print axioms NativeDelay.layer.step
#print axioms NativeDelay.face_layer
#print axioms NativeDelay.face_dim
