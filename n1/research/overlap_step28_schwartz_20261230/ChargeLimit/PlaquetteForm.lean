import ChargeLimit.PlaquetteCoordinates

/-! A real block Gram form on all sites and all six independent
orientations. The site in the color index is essential. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

abbrev Color (N : ℕ+) := Lattice N × Fin 3

def row (p : Square N) (s : Color N) (X : Retained N) : ℝ :=
  if p.1 = s.1 then flux p s.2 X else 0

lemma row_cont (p : Square N) (s : Color N) : Continuous (row p s) := by
  unfold row
  by_cases h : p.1 = s.1
  · simpa only [if_pos h] using flux_cont p s.2
  simp only [if_neg h]
  exact continuous_const

def entry (p q : Square N) (X : Retained N) : ℝ :=
  ∑ s : Color N, row p s X * row q s X

lemma entry_cont (p q : Square N) : Continuous (entry p q) :=
  continuous_finsetSum _ fun s _ => (row_cont p s).mul (row_cont q s)

lemma entry_formula (p q : Square N) (X : Retained N) :
    entry p q X =
      if p.1 = q.1 then ∑ b, flux p b X * flux q b X else 0 := by
  rw [entry,Fintype.sum_prod_type,Finset.sum_eq_single p.1]
  · by_cases h : p.1 = q.1
    · simp [row,h]
    simp [row,h,Ne.symm h]
  · intro x _ hx
    simp only [row,if_neg (Ne.symm hx),zero_mul,Finset.sum_const_zero]
  exact fun hn => absurd (Finset.mem_univ p.1) hn

lemma entry_diag (p : Square N) (X : Retained N) : entry p p X = energy (X.2 p) := by
  rw [entry_formula,if_pos rfl]
  simp only [flux,← sq,component_sq]

lemma entry_symm (p q : Square N) : entry p q = entry q p := by
  funext X
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def vector (v : Square N → ℝ) (s : Color N) (X : Retained N) : ℝ :=
  ∑ p, v p * row p s X

def power (v : Square N → ℝ) (X : Retained N) := ∑ s, (vector v s X)^2

lemma power_nonneg (v : Square N → ℝ) (X : Retained N) : 0 ≤ power v X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma power_cont (v : Square N → ℝ) : Continuous (power v) :=
  continuous_finsetSum _ fun s _ => (continuous_finsetSum _ fun p _ =>
    continuous_const.mul (row_cont p s)).pow 2

end ChargeLimit.Plaquette
