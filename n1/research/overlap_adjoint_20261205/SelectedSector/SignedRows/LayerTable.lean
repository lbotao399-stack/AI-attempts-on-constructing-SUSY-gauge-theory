import SignedRows.LengthClass
import GroupedPaths.PathMatrices
import SignedRows.ClassBoxes
import SignedRows.TableScale
import SignedRows.UniformOutput

/-! Numerical table of one vector of charged lengths. A pair uses its original ordered row exactly when the endpoint classes agree. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualWickTablePolynomial851
variable {Ω Y : Type} [Fintype Y] [LinearOrder Y] {n : ℕ} {α s b h : ℝ}
  (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n))
  (x : Ω) (τ : Fin n → ℕ)

def layerOpen (i : Fin n) (y : Y) (k : ℕ) := layer (A.get i y) x k
def layerPair (i j : Fin n) (k : ℕ) := layer (C.get i j) x k

def layerTable (y : Finset Y) :=
  actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
    (openClass (layerOpen A x) τ) (pairClass (layerPair C x) τ) (List.finRange n) y

def up (k : ℕ) : ℂ := (Real.exp ((k:ℝ)/2) : ℂ)

omit [Fintype Y] [LinearOrder Y] in
theorem up_open (ha : 0 ≤ α) (i : Fin n) (y : Y) :
    ‖up (τ i) * openClass (layerOpen A x) τ i y‖ ≤ A.price i y := by
  rw [up, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact layer_half (A.get i y) ha x (τ i)

theorem up_pair (ha : 0 ≤ α) (i j : Fin n) :
    ‖(up (τ i)*up (τ j)) * pairClass (layerPair C x) τ i j‖ ≤ C.price i j := by
  by_cases e : τ i = τ j
  · rw [pairClass, if_pos e, ← e, up, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, add_halves]
    exact layer_bound (C.get i j) ha x (τ i)
  rw [pairClass, if_neg e, mul_zero, norm_zero]
  exact C.nonneg i j

theorem raised (ha : 0 ≤ α) (c : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (y : Finset Y) :
    (∏ i, Real.exp ((τ i:ℝ)/2)) * ‖layerTable A C x τ y‖ ≤ basisPrice A.price b y := by
  have sq (i : Fin n) : ∑ j, ‖(up (τ i)*up (τ j)) * pairClass (layerPair C x) τ i j‖^2 ≤ b^2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (up_pair C x τ ha i j) 2).trans (c i)
  have eq := basisPrice_bound (up_open A x τ ha)
    (fun i j => (up (τ i)*up (τ j)) * pairClass (layerPair C x) τ i j)
    sq (List.finRange n) (by simp) y
  rw [scale_fin _ _ _ (fun i => up (τ i)), norm_mul, norm_prod] at eq
  simpa only [layerTable, up, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using eq

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.layerOpen
#print axioms XuGap.SignedRows.layerPair
#print axioms XuGap.SignedRows.layerTable
#print axioms XuGap.SignedRows.up
#print axioms XuGap.SignedRows.up_open
#print axioms XuGap.SignedRows.up_pair
#print axioms XuGap.SignedRows.raised
