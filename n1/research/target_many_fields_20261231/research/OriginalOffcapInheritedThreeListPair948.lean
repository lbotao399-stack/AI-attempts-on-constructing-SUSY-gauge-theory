import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
open scoped BigOperators Matrix

namespace OriginalOffcapInheritedThreeListPair948

variable {ι : Type*}
/-- Original Fixed marks §2: raw centered source list first, then incoming
exterior list, then canonical comparison list. -/
inductive ActualList | raw | inherited | comparison deriving DecidableEq
variable (side : ι → ActualList)

/-- Fixed marks raw, incoming exterior and canonical comparison lists. Raw centered letters already anticommute; alternating the other two blocks affects internal contractions only. -/
noncomputable def continuedPair (c : ι → ι → ℂ) (i j : ι) : ℂ :=
  if side i = side j then (c i j - c j i) / 2 else c i j

theorem continuedPair_same (c : ι → ι → ℂ) (i j : ι)
    (h : side i = side j) :
    continuedPair side c i j = (c i j - c j i) / 2 := by
  simp [continuedPair, h]

theorem continuedPair_mixed (c : ι → ι → ℂ) (i j : ι)
    (h : side i ≠ side j) : continuedPair side c i j = c i j := by
  simp [continuedPair, h]

theorem continuedPair_intact (c : ι → ι → ℂ) (i j : ι)
    (h : side i = side j) (hCAR : c i j + c j i = 0) :
    continuedPair side c i j = c i j := by
  rw [continuedPair_same side c i j h]
  have he : c j i = - c i j := by linear_combination hCAR
  rw [he]
  ring

theorem continuedPair_norm_le (c : ι → ι → ℂ) (i j : ι) :
    ‖continuedPair side c i j‖ ≤ ‖c i j‖ + ‖c j i‖ := by
  by_cases h : side i = side j
  · rw [continuedPair_same side c i j h, norm_div]
    have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hn]
    have ht := norm_sub_le (c i j) (c j i)
    have h0 := norm_nonneg (c i j - c j i)
    linarith
  · rw [continuedPair_mixed side c i j h]
    exact le_add_of_nonneg_right (norm_nonneg _)

section Rows
variable [Fintype ι]

/-- Both full old row and column sums are used: 2b is safe for the
combined list, without a false preservation of the sharp original b. -/
theorem continuedPair_row_le (c : ι → ι → ℂ) (b : ℝ)
    (hr : ∀ i, (∑ j, ‖c i j‖) ≤ b)
    (hc : ∀ j, (∑ i, ‖c i j‖) ≤ b) (i : ι) :
    (∑ j, ‖continuedPair side c i j‖) ≤ 2*b := by
  calc
    (∑ j, ‖continuedPair side c i j‖) ≤ ∑ j, (‖c i j‖+‖c j i‖) :=
      Finset.sum_le_sum (fun j _ => continuedPair_norm_le side c i j)
    _ = (∑ j, ‖c i j‖)+(∑ j, ‖c j i‖) := Finset.sum_add_distrib
    _ ≤ 2*b := by linarith [hr i, hc i]

theorem continuedPair_col_le (c : ι → ι → ℂ) (b : ℝ)
    (hr : ∀ i, (∑ j, ‖c i j‖) ≤ b)
    (hc : ∀ j, (∑ i, ‖c i j‖) ≤ b) (j : ι) :
    (∑ i, ‖continuedPair side c i j‖) ≤ 2*b := by
  calc
    (∑ i, ‖continuedPair side c i j‖) ≤ ∑ i, (‖c i j‖+‖c j i‖) :=
      Finset.sum_le_sum (fun i _ => continuedPair_norm_le side c i j)
    _ = (∑ i, ‖c i j‖)+(∑ i, ‖c j i‖) := Finset.sum_add_distrib
    _ ≤ 2*b := by linarith [hr j, hc j]


/-- Literal original Regions sender/acceptor auxiliary price u=√(2b)/h:
use the actual continued rows and count every target signed label once. -/
theorem continuedPair_send_accept_price (c : ι → ι → ℂ) (b h s : ℝ)
    (hb : 0 < b) (hh : 0 < h)
    (hr : ∀ i, (∑ j, ‖c i j‖) ≤ b)
    (hc : ∀ j, (∑ i, ‖c i j‖) ≤ b) (i : ι) :
    s + (∑ j, ‖continuedPair side c i j‖) /
       ((Real.sqrt (2*b)/h)*h^2) + Real.sqrt (2*b)/h
      ≤ s + 2*(Real.sqrt (2*b)/h) := by
  have hs : 0 < Real.sqrt (2*b) := Real.sqrt_pos.2 (by linarith)
  have hd : 0 < (Real.sqrt (2*b)/h)*h^2 :=
    mul_pos (div_pos hs hh) (pow_pos hh 2)
  have hq := div_le_div_of_nonneg_right (continuedPair_row_le side c b hr hc i) hd.le
  have he : (2*b)/((Real.sqrt (2*b)/h)*h^2) = Real.sqrt (2*b)/h := by
    apply (div_eq_iff (ne_of_gt hd)).2
    calc
      2*b = (Real.sqrt (2*b))^2 := (Real.sq_sqrt (show 0 ≤ 2*b by linarith)).symm
      _ = (Real.sqrt (2*b)/h) * ((Real.sqrt (2*b)/h)*h^2) := by
        field_simp [ne_of_gt hh]
  rw [he] at hq
  linarith

end Rows

section MatrixBlock
variable [Fintype ι] [DecidableEq ι]

/-- Actual incoming mixed creator/removal CAR block. The expression
need not vanish when the bounded off-cap extension is not a projection. -/
noncomputable def incomingCAR (P : Matrix ι ι ℂ) : Matrix ι ι ℂ := P.conjTranspose * (1-P)

theorem incomingCAR_intact (P : Matrix ι ι ℂ)
    (hH : P.conjTranspose = P) (hP : P*P=P) : incomingCAR P = 0 := by
  rw [incomingCAR, hH, Matrix.mul_sub, Matrix.mul_one, hP, sub_self]

end MatrixBlock

/-- The orientation average over one actual internal pair factors from
all remaining matching slots; mixed pairs retain their ordered factor. -/
theorem sameBlock_orientation_factor (a b rest : ℂ) :
    (a*rest - b*rest)/2 = ((a-b)/2)*rest := by ring


section ActualMatchingOrientation

/-- At a fixed actual matching, enumerate ONLY each internal orientation
with its normalized sign. Mixed pairs have their original orientation. -/
noncomputable def orientedWeightedTerms (c : ι → ι → ℂ) : List (ι × ι) → List ℂ
  | [] => [1]
  | (i,j) :: ps =>
    let rest := orientedWeightedTerms c ps
    if side i = side j then
      rest.map (fun x => (c i j / 2) * x) ++
      rest.map (fun x => (-c j i / 2) * x)
    else rest.map (fun x => c i j * x)

private theorem sum_map_mul_left_exact (a : ℂ) (xs : List ℂ) :
    (xs.map (fun x => a*x)).sum = a*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

/-- All internal orientations at distinct actual pair occurrences factor
exactly into the continued kernel. No factorial for orientation choices. -/
theorem orientedWeightedTerms_sum (c : ι → ι → ℂ) (ps : List (ι × ι)) :
    (orientedWeightedTerms side c ps).sum =
      (ps.map (fun p => continuedPair side c p.1 p.2)).prod := by
  induction ps with
  | nil => simp [orientedWeightedTerms]
  | cons p ps ih =>
    rcases p with ⟨i,j⟩
    by_cases h : side i = side j
    · simp [orientedWeightedTerms, h, continuedPair, List.sum_append,
        sum_map_mul_left_exact, ih]
      ring
    · simp [orientedWeightedTerms, h, continuedPair,
        sum_map_mul_left_exact, ih]

end ActualMatchingOrientation

end OriginalOffcapInheritedThreeListPair948

#print axioms OriginalOffcapInheritedThreeListPair948.continuedPair_intact
#print axioms OriginalOffcapInheritedThreeListPair948.continuedPair_row_le
#print axioms OriginalOffcapInheritedThreeListPair948.continuedPair_col_le
#print axioms OriginalOffcapInheritedThreeListPair948.incomingCAR_intact
#print axioms OriginalOffcapInheritedThreeListPair948.sameBlock_orientation_factor

#print axioms OriginalOffcapInheritedThreeListPair948.orientedWeightedTerms_sum

#print axioms OriginalOffcapInheritedThreeListPair948.continuedPair_send_accept_price
