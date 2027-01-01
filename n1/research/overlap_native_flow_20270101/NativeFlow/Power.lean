import NativeFlow.Terminal
import NativeFlow.Dilation

/-! Compute the exact coefficient of a terminal word. The word weight and the profile length contribute independently. -/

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

variable {d : ℕ} {J : Label →ₗ[ℂ] Raw}
variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {R W : List (Layer Field d)} {A : Start d}
variable {F : Terminal}

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)

theorem word_value (tr : Trajectory) (w : Width) (N : ℕ) (F : Terminal)
    (x : Rows Field Unit d) (γ : List (Fin 4)) (l : List Factor) :
    coeffL l (out tr w N F d x γ) = radius tr w N ^ γ.length *
      (lengthPower (tr.a N) (wordWeight l) * coeffL l (emit (pack F d) d x γ)) := by
  rw [expression,map_smul,per_word (tr.a_pos _),smul_eq_mul]

theorem word_price (tr : Trajectory) (w : Width) (N : ℕ) (F : Terminal)
    (x : Rows Field Unit d) (γ : List (Fin 4)) (l : List Factor) :
    ‖coeffL l (out tr w N F d x γ)‖ =
      (w.b N : ℝ) ^ (2 * γ.length) *
        tr.a N ^ ((γ.length : ℝ) + (wordWeight l : ℝ) / 2) *
          ‖coeffL l (emit (pack F d) d x γ)‖ := by
  rw [word_value,norm_mul,norm_pow,width_norm,norm_mul,lengthPower,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (tr.a_pos _) _),
    Real.rpow_add (tr.a_pos _),Real.rpow_natCast,pow_mul,mul_pow]
  ring

theorem exact_weight (e : levelWords F d) (x : Rows Field Unit d)
    (γ : List (Fin 4)) (l : List Factor) (big : d < wordWeight l + 2 * γ.length) :
    coeffL l (emit (pack F d) d x γ) = 0 := by
  rw [collect_at,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  split
  next a =>
    by_contra h
    have b := in_word (l := l) (e _ (pos j) (small j) (x j)) h
    exact (not_lt_of_ge (cost j)) (by rwa [a,b] at big)
  · exact map_zero _

end NativeFlow

#print axioms NativeFlow.word_value
#print axioms NativeFlow.word_price
#print axioms NativeFlow.exact_weight
