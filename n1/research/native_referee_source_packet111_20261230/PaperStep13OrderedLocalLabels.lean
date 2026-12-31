import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-! Actual Curved/Integration ordered label algebra: a product of
rectangular matrices only contracts its actual intermediate index.
No commuting or factorwise independent measure is used. A complete
physical path/owner label must pay the row cap externally. -/
noncomputable section
open Set Matrix
open scoped BigOperators
namespace Paper.Step13OrderedLocalLabels

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def rowPrice (A:Matrix I J ℂ) (i:I):ℝ:=∑ j,‖A i j‖

omit [Fintype I] in
theorem rectangular_row_price (A:Matrix I J ℂ) (B:Matrix J K ℂ)
    (a b:ℝ) (hb:0≤b)
    (hA:∀ i,rowPrice A i≤a) (hB:∀ j,rowPrice B j≤b) (i:I):
    rowPrice (A*B) i≤a*b:=by
  unfold rowPrice
  calc
    _≤∑ k:K,∑ j:J,‖A i j‖*‖B j k‖:=by
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (by simp only [norm_mul]; exact le_rfl)
    _=∑ j:J,‖A i j‖*(∑ k:K,‖B j k‖):=by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _≤∑ j:J,‖A i j‖*b:=by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)
    _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA i) hb

omit [Fintype I] [Fintype K] in
/-- Ordered matrix multiplication is holomorphic in literal entries
without requiring all matrices in one operator norm chart. -/
theorem rectangular_holomorphic {U:Set ℂ}
    (A:ℂ→Matrix I J ℂ) (B:ℂ→Matrix J K ℂ)
    (hA:∀ i j,DifferentiableOn ℂ (fun z=>A z i j) U)
    (hB:∀ j k,DifferentiableOn ℂ (fun z=>B z j k) U) (i:I) (k:K):
    DifferentiableOn ℂ (fun z=>(A z*B z) i k) U:=by
  simp only [Matrix.mul_apply]
  have h:DifferentiableOn ℂ (∑ j:J,fun z=>A z i j*B z j k) U:=
    DifferentiableOn.sum (fun j _=>(hA i j).mul (hB j k))
  have e:(∑ j:J,fun z=>A z i j*B z j k)=(fun z=>∑ j:J,A z i j*B z j k):=by
    funext z
    simp only [Finset.sum_apply]
  rw [←e]
  exact h

variable [DecidableEq I]

/-- A path word retains its full given order in the complete label.
A path term can be integrated later with actual shared marginal. -/
def orderedWord (A:ℂ→I→Matrix I I ℂ) (w:List I) (z:ℂ):Matrix I I ℂ:=
  (w.map (A z)).prod

theorem ordered_word_holomorphic {U:Set ℂ}
    (A:ℂ→I→Matrix I I ℂ) (h:∀ x i j,DifferentiableOn ℂ (fun z=>A z x i j) U)
    (w:List I):
    ∀ i j,DifferentiableOn ℂ (fun z=>orderedWord A w z i j) U:=by
  induction w with
  | nil=>intro i j; exact differentiableOn_const _
  | cons a w ih =>
    intro i j
    simpa only [orderedWord,List.map_cons,List.prod_cons] using
      rectangular_holomorphic (fun z=>A z a) (fun z=>orderedWord A w z) (h a) ih i j

theorem ordered_word_row_price (A:ℂ→I→Matrix I I ℂ) (z:ℂ)
    (p:I→ℝ) (hp:∀ x,0≤p x)
    (h:∀ x i,rowPrice (A z x) i≤p x) (w:List I):
    ∀ i,rowPrice (orderedWord A w z) i≤(w.map p).prod:=by
  induction w with
  | nil =>
    intro i
    simp [orderedWord,rowPrice,Matrix.one_apply,apply_ite,norm_one,norm_zero]
  | cons a w ih =>
    intro i
    have hb:0≤(w.map p).prod:=List.prod_nonneg (by
      intro x hx
      obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
      exact hp y)
    simpa only [orderedWord,List.map_cons,List.prod_cons] using
      rectangular_row_price (A z a) (orderedWord A w z) (p a) (w.map p).prod hb (h a) ih i

end Paper.Step13OrderedLocalLabels
#print axioms Paper.Step13OrderedLocalLabels.rectangular_row_price
#print axioms Paper.Step13OrderedLocalLabels.rectangular_holomorphic
#print axioms Paper.Step13OrderedLocalLabels.ordered_word_holomorphic
#print axioms Paper.Step13OrderedLocalLabels.ordered_word_row_price
