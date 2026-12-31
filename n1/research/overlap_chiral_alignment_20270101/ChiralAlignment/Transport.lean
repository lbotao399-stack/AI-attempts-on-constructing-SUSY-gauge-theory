import ChiralAlignment.Tail

/-! Exact suffix product on the two original columns. Division by the even scale alone preserves every odd contribution, including a zero odd factor. -/

noncomputable section

open Filter Topology Set Function
open Complex ChargedWave
namespace ChiralAlignment

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def mixBy (r : ℝ) (u v : V) : V :=
  (1 / 2 : ℂ) • ((u + v) + (r:ℂ) • (u - v))

def even (s : ℕ → Step) (q N : ℕ) := ∏ j ∈ Finset.Ico q N, (s j).even
def odd (s : ℕ → Step) (q N : ℕ) := ∏ j ∈ Finset.Ico q N, (s j).odd

def forward (s : ℕ → Step) (q N : ℕ) (u v : V) :=
  carried (fun j => s (q+j)) u v (N-q)

theorem split (s : ℕ → Step) (q N : ℕ) (u v : V) :
    let w := forward s q N u v
    w.1 + w.2 = (even s q N : ℂ) • (u + v) ∧
      w.1 - w.2 = (odd s q N : ℂ) • (u - v) := by
  dsimp only [forward,even,odd]
  rw [plus_prod,minus_prod,Finset.prod_Ico_eq_prod_range,Finset.prod_Ico_eq_prod_range]
  exact ⟨rfl,rfl⟩

theorem undo (s : ℕ → Step) (q N : ℕ) (u v : V) (h : even s q N ≠ 0) :
    let w := forward s q N u v
    ((even s q N : ℂ)⁻¹) • w.1 = mixBy (tail s q N) u v ∧
    ((even s q N : ℂ)⁻¹) • w.2 = mixBy (tail s q N) v u := by
  have r : tail s q N = odd s q N / even s q N := Finset.prod_div_distrib
  have n : (even s q N : ℂ) ≠ 0 := by exact_mod_cast h
  let w := forward s q N u v
  obtain ⟨p,m⟩ := split s q N u v
  have a : (even s q N : ℂ)⁻¹ • (w.1 + w.2) = u + v := by
    rw [p,inv_smul_smul₀ n]
  have b : (even s q N : ℂ)⁻¹ • (w.1 - w.2) = (tail s q N : ℂ) • (u - v) := by
    rw [m,smul_smul,r,Complex.ofReal_div,div_eq_inv_mul]
  unfold mixBy
  dsimp only
  constructor
  · linear_combination (norm := module) (1/2:ℂ) • a + (1/2:ℂ) • b
  · linear_combination (norm := module) (1/2:ℂ) • a - (1/2:ℂ) • b

theorem even_ne {s : ℕ → Step} {b : ℕ → ℝ} {q N : ℕ} (h : Allow s b q N) :
    even s q N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j t => (h j t).1

theorem change_one (u v : V) : mixBy 1 u v = u := by
  unfold mixBy
  rw [Complex.ofReal_one]
  module

end ChiralAlignment

#print axioms ChiralAlignment.split
#print axioms ChiralAlignment.undo
#print axioms ChiralAlignment.even_ne
#print axioms ChiralAlignment.change_one
