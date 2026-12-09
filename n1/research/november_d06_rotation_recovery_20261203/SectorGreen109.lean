import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06.SectorGreen109

theorem capPrefactor : (1.05:ℝ)*3.03/(2*0.99^2*0.74*0.25) < 10 := by norm_num
theorem greedyBudget (ρ δ : ℝ) (hδ : 0 < δ) (hρ : ρ ≤ δ/1024) :
    400*(ρ/δ) ≤ 25/64 := by
  have : ρ/δ ≤ 1/1024 := (div_le_iff₀ hδ).2 (by linarith)
  linarith
theorem capMargins (δ θ t a : ℝ) (hθ : θ ≤ 0.26*δ) (ha : δ ≤ a)
    (ht : a < t+θ) : 0.74*δ < t := by linarith

#print axioms capPrefactor
#print axioms greedyBudget
#print axioms capMargins
end D06.SectorGreen109
