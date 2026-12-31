import PairedWords.UniformPiece
import PairedWords.CellMean

/-! One representative per residue class in each oriented cell. Axis ν of the lattice is direction ν + 1 on the tests. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}

abbrev Ranges (m : ℕ) := Fin 4 → Fin m

def steps (s : Direction) (j : Ranges m) (ν : Fin 4) : ℤ :=
  if s (ν+1) then ((j ν).val : ℤ) else -((j ν).val : ℤ)

def offsetVec (tr : Trajectory) (N : ℕ) (s : Direction) (j : Ranges m) : E4 :=
  latticeVec tr N (steps s j)

theorem step_size (h : (m : ℝ) * tr.a N ≤ R) (s : Direction) (j : Ranges m) :
    inward s R (offsetVec tr N s j) := by
  intro ν
  have a := tr.a_pos N
  have b : 0 ≤ tr.a N * ((j (ν-1)).val : ℝ) := by positivity
  have c : tr.a N * ((j (ν-1)).val : ℝ) ≤ R := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (j _).isLt.le) a.le).trans h
  rw [offsetVec,vec_apply,steps,sub_add_cancel]
  by_cases hs : s ν = true
  · simp only [if_pos hs,Int.cast_natCast,abs_of_nonneg b]
    exact ⟨c,b⟩
  · simp only [if_neg hs,Int.cast_neg,Int.cast_natCast,mul_neg,abs_neg,abs_of_nonneg b]
    exact ⟨c,neg_nonpos.mpr b⟩

def CellAverage (D : Notes tr) (z : ScalarMap) (i N : ℕ) (V : Label) (R : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (m : ℝ) * tr.a N ≤ R ∧
    ∀ (s : Direction) (f : Test), InBox tr i f →
      (∀ j : Ranges m, InBox tr i (shiftT (offsetVec tr N s j) f)) →
      z i N V f = cellMean (fun j : Ranges m => D.z i N V (shiftT (offsetVec tr N s j) f))

#print axioms PairedWords.Ranges
#print axioms PairedWords.steps
#print axioms PairedWords.offsetVec
#print axioms PairedWords.step_size
#print axioms PairedWords.CellAverage

end PairedWords
end
