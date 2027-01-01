import NativeFlow.History

/-! The multiplier in Short (7) belongs on the raw Wick field of the actual starting level. Its doubled input weight belongs in the exponent. -/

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

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}

def initialFactor (tr : Trajectory) (q t n : ℕ) : ℂ :=
  ((tr.a q / tr.a t) ^ ((n : ℝ) / 2 - 4) : ℝ)

theorem start_pos (tr : Trajectory) (q t n : ℕ) : initialFactor tr q t n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
    (div_pos (tr.a_pos q) (tr.a_pos t)) _).ne'

theorem start_ratio (tr : Trajectory) (q t n : ℕ) :
    initialFactor tr q t n = (lengthPower (tr.a q / tr.a t) n) /
      ((mesh tr q / mesh tr t) ^ 4) := by
  rw [initialFactor,lengthPower,mesh,mesh,
    Real.rpow_sub (div_pos (tr.a_pos q) (tr.a_pos t)),
    show (4:ℝ) = ((4:ℕ) : ℝ) by norm_num, Real.rpow_natCast,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_div]

def place (tr : Trajectory) (q t : ℕ) (A : Start d) : Start d :=
  {A with transfer := fun n => initialFactor tr q t n • A.transfer n}

theorem placed (tr : Trajectory) (q t : ℕ) (A : Start d) (n : ℕ) (v : Label) :
    (place tr q t A).seed n v = initialFactor tr q t n • A.seed n v := rfl

theorem placed_fit (tr : Trajectory) (q t : ℕ) (A : Start d) (n : ℕ) (v : Label) :
    (place tr q t A).e n v = initialFactor tr q t n • A.e n v := by
  rw [Start.e,LinearMap.comp_apply,placed,map_smul]
  rfl

end NativeFlow

#print axioms NativeFlow.start_pos
#print axioms NativeFlow.start_ratio
#print axioms NativeFlow.placed
#print axioms NativeFlow.placed_fit
