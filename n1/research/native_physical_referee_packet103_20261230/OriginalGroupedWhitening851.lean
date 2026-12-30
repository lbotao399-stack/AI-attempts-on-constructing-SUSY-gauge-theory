import Paper.Pfaffian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Common whole-height grouped determinant undo on the actual
paired mode minors. Whitening external rows acts on every occurrence
by the SAME matrix, so coefficient grouping commutes with the
congruence. No inverse Gram norm in the resulting absolute bound. -/
noncomputable section
open Matrix Equiv
open scoped BigOperators Matrix
namespace Overlap.SeaMass.GroupedWhitening

variable {n κ α σ : Type*} [Fintype n] [DecidableEq n]
  [Fintype κ] [DecidableEq σ]

theorem whitening_det_factor (S G : Matrix n n ℂ)
    (h : S*G*Sᴴ=1) :
    ‖det S‖ * Real.sqrt ‖det G‖ = 1 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] at hd
  have hn := congrArg norm hd
  simp only [norm_mul,norm_star,norm_one] at hn
  have hn' : ‖det S‖^2*‖det G‖=1 := by nlinarith only [hn]
  have hs := congrArg Real.sqrt hn'
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hs
  exact hs

/-- Author's exact Pfaffian congruence, with left row action. -/
theorem whiten_pfaffian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι×Bool ≃ n) (A S : Matrix n n ℂ) :
    Paper.pfaffian e (S*A*Sᵀ) = det S * Paper.pfaffian e A := by
  simpa using Paper.pfaffian_congr e A Sᵀ

def modeMinor (B : Matrix κ n ℂ) (e : n ↪ κ) : Matrix n n ℂ :=
  B.submatrix e id

omit [DecidableEq n] [Fintype κ] in
theorem modeMinor_right (B : Matrix κ n ℂ) (e : n ↪ κ) (S : Matrix n n ℂ) :
    modeMinor (B*Sᵀ) e = modeMinor B e*Sᵀ := by
  ext i j
  simp [modeMinor,Matrix.mul_apply]

omit [Fintype κ] in
theorem modeMinor_whiten_det (B : Matrix κ n ℂ) (e : n ↪ κ) (S : Matrix n n ℂ) :
    det (modeMinor (B*Sᵀ) e) = det S * det (modeMinor B e) := by
  rw [modeMinor_right,Matrix.det_mul,Matrix.det_transpose,mul_comm]

/-- The same selected complete paired-mode roster as the actual
grouped exterior minor identity; a weight is attached to its entire
paired-mode subset, not an external slot. -/
def groupedCoeff (A : Finset α) (key : α → σ) (e : α → n ↪ κ)
    (w : α → ℂ) (B : Matrix κ n ℂ) (k : σ) : ℂ :=
  ∑ j ∈ A.filter (fun j => key j=k), det (modeMinor B (e j))*w j

omit [Fintype κ] in
theorem groupedCoeff_whiten (A : Finset α) (key : α → σ)
    (e : α → n ↪ κ) (w : α → ℂ) (B : Matrix κ n ℂ)
    (S : Matrix n n ℂ) (k : σ) :
    groupedCoeff A key e w (B*Sᵀ) k = det S * groupedCoeff A key e w B k := by
  unfold groupedCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [modeMinor_whiten_det]
  ring

def groupedL1 (A : Finset α) (key : α → σ) (e : α → n ↪ κ)
    (w : α → ℂ) (B : Matrix κ n ℂ) : ℝ :=
  ∑ k ∈ A.image key, ‖groupedCoeff A key e w B k‖

omit [Fintype κ] in
theorem groupedL1_whiten (A : Finset α) (key : α → σ)
    (e : α → n ↪ κ) (w : α → ℂ) (B : Matrix κ n ℂ)
    (S : Matrix n n ℂ) :
    groupedL1 A key e w (B*Sᵀ) = ‖det S‖ * groupedL1 A key e w B := by
  unfold groupedL1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [groupedCoeff_whiten,norm_mul]

/-- Undo actual Gram whitening without a small-Gram inverse loss.
Here the external row matrix is Bᵀ; a chiral block-diagonal S is
allowed. Actual finite mode keys supplied by the paired-minor theorem. -/
theorem groupedL1_undo_whitening (A : Finset α) (key : α → σ)
    (e : α → n ↪ κ) (w : α → ℂ) (B : Matrix κ n ℂ)
    (S : Matrix n n ℂ) (h : S*(Bᵀ*(Bᵀ)ᴴ)*Sᴴ=1) :
    groupedL1 A key e w B =
      Real.sqrt ‖det (Bᵀ*(Bᵀ)ᴴ)‖ * groupedL1 A key e w (B*Sᵀ) := by
  rw [groupedL1_whiten]
  have hf := whitening_det_factor S (Bᵀ*(Bᵀ)ᴴ) h
  calc
    _ = (‖det S‖ * Real.sqrt ‖det (Bᵀ*(Bᵀ)ᴴ)‖) *
          groupedL1 A key e w B := by rw [hf,one_mul]
    _ = _ := by ring

omit [Fintype κ] in
theorem modeMinor_zero_of_dependence (B : Matrix κ n ℂ) (e : n ↪ κ)
    (v : n → ℂ) (hv : v≠0) (h : B*ᵥv=0) :
    det (modeMinor B e)=0 := by
  apply (Matrix.exists_mulVec_eq_zero_iff).mp
  refine ⟨v,hv,?_⟩
  funext i
  have hi := congrFun h (e i)
  simpa [modeMinor,Matrix.mulVec,dotProduct] using hi

omit [Fintype κ] in
theorem groupedL1_zero_of_dependence (A : Finset α) (key : α → σ)
    (e : α → n ↪ κ) (w : α → ℂ) (B : Matrix κ n ℂ)
    (v : n → ℂ) (hv : v≠0) (h : B*ᵥv=0) :
    groupedL1 A key e w B=0 := by
  unfold groupedL1 groupedCoeff
  apply Finset.sum_eq_zero
  intro k _
  have hx : (∑ j ∈ A.filter (fun j => key j=k), det (modeMinor B (e j))*w j)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [modeMinor_zero_of_dependence B (e j) v hv h,zero_mul]
  rw [hx,norm_zero]

#print axioms Overlap.SeaMass.GroupedWhitening.whitening_det_factor
#print axioms Overlap.SeaMass.GroupedWhitening.whiten_pfaffian
#print axioms Overlap.SeaMass.GroupedWhitening.modeMinor_whiten_det
#print axioms Overlap.SeaMass.GroupedWhitening.groupedCoeff_whiten
#print axioms Overlap.SeaMass.GroupedWhitening.groupedL1_whiten
#print axioms Overlap.SeaMass.GroupedWhitening.groupedL1_undo_whitening
#print axioms Overlap.SeaMass.GroupedWhitening.modeMinor_zero_of_dependence
#print axioms Overlap.SeaMass.GroupedWhitening.groupedL1_zero_of_dependence
end Overlap.SeaMass.GroupedWhitening
