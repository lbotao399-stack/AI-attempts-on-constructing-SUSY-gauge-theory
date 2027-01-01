import NativeFlow.Variables
import NativeFlow.Inversion

/-! The multiplier of a lattice polynomial is the already graded dilation at the square root of the spacing. Include repeated derivative directions. -/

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

open LatticeGap (wordWeight Factor word)
open WeightTurn

theorem root_power {a : ℝ} (ha : 0 < a) (n : ℕ) :
    lengthPower a n = (Real.sqrt a : ℂ) ^ n := by
  rw [lengthPower,Real.sqrt_eq_rpow,← Complex.ofReal_pow,← Real.rpow_mul_natCast ha.le,
    show (1:ℝ)/2*n = n/2 by ring]

theorem agrees_dilation {a : ℝ} (ha : 0 < a) (P : Raw) :
    scaled a P = weightMap (Real.sqrt a) P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p => rw [letter,on_letter,root_power ha]
  | add P Q e h => rw [map_add,map_add,e,h]
  | mul P Q e h => rw [map_mul,map_mul,e,h]

theorem scales_piece {a : ℝ} (ha : 0 < a) (n : ℕ) (P : Raw) :
    scaled a (piece n P) = lengthPower a n • piece n P := by
  induction LatticeDag.Symmetry.mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    rw [piece_word]
    split
    · next e => rw [letters ha,e]
    · rw [map_zero,smul_zero]
  | zero => simp
  | add x y _ _ e h => rw [map_add,map_add,e,h,smul_add]
  | smul c x _ e => rw [map_smul,map_smul,e,smul_comm]

theorem levels {a : ℝ} (ha : 0 < a) {n : ℕ} {P : Raw} (e : piece n P = P) :
    scaled a P = lengthPower a n • P := by
  simpa only [e] using scales_piece ha n P

theorem in_word {P : Raw} {l : List Factor} {n : ℕ} (h : piece n P = P)
    (b : LatticeGap.coeff l P ≠ 0) : wordWeight l = n := by
  by_contra e
  have g := WeightTurn.pick n l P
  rw [h,if_neg e] at g
  exact b g

end NativeFlow

#print axioms NativeFlow.root_power
#print axioms NativeFlow.agrees_dilation
#print axioms NativeFlow.scales_piece
#print axioms NativeFlow.levels
#print axioms NativeFlow.in_word
