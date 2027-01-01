import NativeBound.Prices

/-! Keep the physical word power separate from the losses at the two ends of the interval. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}

def canonical (d h l : ℕ) (ε : ℝ) := -ε - ((d:ℝ) - 2*h - l)/2

theorem apart {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (d h l : ℕ) (ε : ℝ) :
    v ^ (-(ε/2)) * (v ^ ((h:ℝ)+(l:ℝ)/2) * (u/v) ^ ((d:ℝ)/2 + ε/2)) =
      u ^ ((d:ℝ)/2 + ε/2) * v ^ canonical d h l ε := by
  rw [Real.div_rpow hu.le hv.le,div_eq_mul_inv (u ^ _) (v ^ _),← Real.rpow_neg hv.le]
  rw [mul_left_comm (v ^ _) (u ^ _),mul_left_comm (v ^ _) (u ^ _),
    ← Real.rpow_add hv,← Real.rpow_add hv]
  congr 2
  unfold canonical
  ring

theorem absorb {f : ℕ → ℝ} (h : Subpower tr f) (q d k l : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N,
      f N * (tr.a N ^ ((k:ℝ)+(l:ℝ)/2) * (tr.a q/tr.a N) ^ ((d:ℝ)/2 + ε/2)) ≤
        C * tr.a N ^ canonical d k l ε := by
  obtain ⟨M,m,c⟩ := h.bound _ (half_pos e)
  have a := tr.a_pos q
  refine ⟨M * tr.a q ^ ((d:ℝ)/2 + ε/2),by positivity,fun N => ?_⟩
  have b := tr.a_pos N
  refine (mul_le_mul_of_nonneg_right (c N) (by positivity)).trans ?_
  rw [mul_assoc,apart a b,mul_assoc]

end NativeBound

#print axioms NativeBound.apart
#print axioms NativeBound.absorb
