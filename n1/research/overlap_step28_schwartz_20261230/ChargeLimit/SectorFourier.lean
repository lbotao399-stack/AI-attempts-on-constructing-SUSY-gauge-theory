import ChargeLimit.SectorRoots
import ChargeLimit.SectorCorrelation

/-! Discrete extraction from 4k+1 readings of the original mixed rows.
On strict tests there is no change to the multiplication convention. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap

def pick (j : ℤ) (z : ℂ) : ℂ := if z = (j:ℂ) then 1 else 0

def extract (k : ℕ) (j : ℤ) (F : ℝ → ℂ) :=
  (∑ n ∈ Finset.range (count k), phase (angle (count k) n) (-j) *
    F (angle (count k) n)) / (count k:ℂ)

lemma count_ne (k : ℕ) : (count k:ℂ) ≠ 0 := by
  exact_mod_cast (show count k ≠ 0 by unfold count; omega)

lemma extract_mode {j q : ℤ} (hj : |j| ≤ 2*(k:ℤ)) (hq : |q| ≤ 2*(k:ℤ)) (v : ℂ) :
    extract k j (fun t => phase t q * v) = pick j q * v := by
  unfold extract
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [orthogonal hj hq,pick]
  by_cases h : q=j
  · rw [h,if_pos rfl,if_pos rfl,one_mul,mul_comm,mul_div_cancel_right₀ _ (count_ne k)]
  simp [h]

theorem extract_sum {ι : Type} [Fintype ι] (q : ι → ℤ) (v : ι → ℂ)
    {j : ℤ} (hj : |j| ≤ 2*(k:ℤ)) (h : ∀ a, |q a| ≤ 2*(k:ℤ)) :
    extract k j (fun t => ∑ a, phase t (q a) * v a) = ∑ a, pick j (q a) * v a := by
  simp only [extract,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => extract_mode hj (h a) (v a)

end ChargeLimit.Sector
