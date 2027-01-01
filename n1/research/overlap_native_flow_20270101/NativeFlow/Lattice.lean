import LatticeCharacter.Raw

/-! Translate lattice units to the polynomial acted upon by polyAt. This changes one factor of weight k by a^(k/2). -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open LatticeGap LatticeDag.Symmetry LatticeCharacter
namespace NativeFlow

def lengthPower (a : ℝ) (k : ℕ) : ℂ := (a ^ ((k:ℝ)/2) : ℝ)

theorem add_weight {a : ℝ} (ha : 0 < a) (j k : ℕ) :
    lengthPower a (j+k) = lengthPower a j * lengthPower a k := by
  simp only [lengthPower,Nat.cast_add,add_div,Real.rpow_add ha,Complex.ofReal_mul]

def scaled (a : ℝ) : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun p => lengthPower a p.1.weight • FreeAlgebra.ι ℂ p

theorem letter (a : ℝ) (p : Factor) :
    scaled a (FreeAlgebra.ι ℂ p) = lengthPower a p.1.weight • FreeAlgebra.ι ℂ p := by
  simp [scaled]

theorem letters {a : ℝ} (ha : 0 < a) (l : List Factor) :
    scaled a (word l) = lengthPower a (wordWeight l) • word l := by
  induction l with
  | nil => simp [word,wordWeight,lengthPower]
  | cons p l ih =>
    change scaled a (FreeAlgebra.ι ℂ p * word l) =
      lengthPower a (p.1.weight + wordWeight l) • (FreeAlgebra.ι ℂ p * word l)
    rw [map_mul,letter,ih,smul_mul_assoc,mul_smul_comm,smul_smul,add_weight ha]

theorem physical {a : ℝ} (ha : 0 < a) {n : ℕ} [NeZero n]
    (U : Config n) (x : Site n) (P : Raw) :
    polyAt a U x (scaled a P) = polyAt 1 U x P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    rw [letter,map_smul]
    simp only [polyAt,FreeAlgebra.lift_ι_apply,smul_smul,lengthPower,neg_div,
      Real.rpow_neg ha.le,Real.one_rpow,← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos ha _).ne']
  | add P Q h k => simp only [map_add,h,k]
  | mul P Q h k => simp only [map_mul,h,k]

end NativeFlow

#print axioms NativeFlow.add_weight
#print axioms NativeFlow.letter
#print axioms NativeFlow.letters
#print axioms NativeFlow.physical
