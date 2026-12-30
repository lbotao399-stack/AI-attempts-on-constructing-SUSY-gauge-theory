import SignedRows.LayerTotal
import SignedRows.SquareSums

/-! Restrict the physical path series to the actual injective word before charging the occurrence classes. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω K Y : Type} {α s b h : ℝ} {n : ℕ} [Fintype K] [Fintype Y] [LinearOrder Y]
  (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : Fin n ↪ K) (x : Ω)

def restrictOpen : Paths Ω α (Fin n) Y := ⟨fun i y => A.get (key i) y⟩
def restrictPair : Paths Ω α (Fin n) (Fin n) := ⟨fun i j => C.get (key i) (key j)⟩

theorem restrict_square (c : squareRows C.price b) :
    squareRows (restrictPair C key).price b := by
  intro i
  let r := fun j => C.price (key i) j ^ 2
  change ∑ j, r (key j) ≤ b^2
  rw [← Finset.sum_map]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans (c (key i))

def wordLayer (τ : Fin n → ℕ) (h : ℝ) (y : Finset Y) :=
  scaledLayer (restrictOpen A key) (restrictPair C key) x τ h y

def wordPrice (τ : Fin n → ℕ) (b h : ℝ) (y : Finset Y) :=
  layerPrice (restrictOpen A key) τ b h y

theorem word_exact (ha : 0 ≤ α) (c : squareRows C.price b) (hh : 0 < h) (y : Finset Y) :
    HasSum (fun τ => wordLayer A C key x τ h y)
      (wordRead (A.read x) (C.read x) key h y) :=
  scaled_exact (restrictOpen A key) (restrictPair C key) x ha (restrict_square C key c) hh y

theorem word_charge (ha : 0 ≤ α) (c : squareRows C.price b) (hh : 0 < h)
    (τ : Fin n → ℕ) (y : Finset Y) :
    reserve τ * ‖wordLayer A C key x τ h y‖ ≤ wordPrice A key τ b h y :=
  scaled_charge (restrictOpen A key) (restrictPair C key) x τ ha (restrict_square C key c) hh y

omit [Fintype K] in
theorem word_total (hh : 0 < h) (o : A.cap s) :
    Summable (fun u : (Fin n → ℕ) × Finset Y => wordPrice A key u.1 b h u.2) ∧
    (∑' u : (Fin n → ℕ) × Finset Y, wordPrice A key u.1 b h u.2) ≤
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.sqrt (1+b^2)*(1+h*s)) / h)^n :=
  ⟨price_summable _ hh, price_total _ hh (fun i => o (key i))⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.restrictOpen
#print axioms XuGap.SignedRows.restrictPair
#print axioms XuGap.SignedRows.restrict_square
#print axioms XuGap.SignedRows.wordLayer
#print axioms XuGap.SignedRows.wordPrice
#print axioms XuGap.SignedRows.word_exact
#print axioms XuGap.SignedRows.word_charge
#print axioms XuGap.SignedRows.word_total
