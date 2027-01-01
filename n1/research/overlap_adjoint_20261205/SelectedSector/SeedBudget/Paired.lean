import SeedBudget.Frozen

/-! Paired three-color local logarithms in the integrand with their physical relative sign. The two positive matrices need only a common spectral interval. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Matrix WindowLog
open PhysicalWindows (Coordinate)
open ActualFiniteSU2OverlapU01 (Link)
variable {l m : ℕ} [NeZero l] [NeZero m] {r μ B : ℝ}
    {A Aflat : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}

def paired (a : A.PosDef) (b : Aflat.PosDef) (hr : 0 ≤ r) (e : Link (l*m)) : ℂ :=
  (((patchTrace b hr e - patchTrace a hr e)/2:ℝ):ℂ)

theorem paired_charge (a : A.PosDef) (b : Aflat.PosDef)
    (ha : (A - μ • (1 : Matrix _ _ ℝ)).PosSemidef)
    (hA : (B • (1 : Matrix _ _ ℝ) - A).PosSemidef)
    (hb : (Aflat - μ • (1 : Matrix _ _ ℝ)).PosSemidef)
    (hB : (B • (1 : Matrix _ _ ℝ) - Aflat).PosSemidef)
    (hm : 0 < μ) (hr : 0 ≤ r) (e : Link (l*m)) :
    (paired a b hr e).re ≤ 3*(Real.log B - Real.log μ)/2 := by
  rw [paired,Complex.ofReal_re]
  linarith only [(trace_bounds a ha hA hm hr e).1,(trace_bounds b hb hB hm hr e).2]

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.paired
#print axioms XuGap.SeedBudget.paired_charge
