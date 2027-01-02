import KernelJets.Products

/-! A label is linear or has two ordered endpoints. Charge both incidences even if the two endpoints coincide. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
open GroupedPaths
variable [DecidableEq ι]

def count (p : ι × Option ι) (i : ι) : ℝ :=
  (if p.1 = i then 1 else 0) + (if p.2 = some i then 1 else 0)

omit [DecidableEq ι] in
def monomial (p : ι × Option ι) (z : ι → ℝ) : ℝ :=
  z p.1 * p.2.elim 1 z

omit [Fintype ι] in
theorem count_nn (p : ι × Option ι) (i : ι) : 0 ≤ count p i := by
  unfold count
  split_ifs <;> norm_num

theorem count_row (p : ι × Option ι) : ∑ i, count p i ≤ 2 := by
  rcases p with ⟨i,_|j⟩ <;> simp [count,Finset.sum_add_distrib]
  norm_num

theorem monomial_le (p : ι × Option ι) (z : ι → ℝ) :
    ‖monomial p z‖ ≤ 1 + ∑ i, count p i*(z i)^2 := by
  rcases p with ⟨i,_|j⟩
  · simp [monomial,count,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z i+1)],by nlinarith [sq_nonneg (z i-1)]⟩
  · simp [monomial,count,add_mul,ite_mul,Finset.sum_add_distrib,Real.norm_eq_abs]
    rw [← abs_mul]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z i+z j)],by nlinarith [sq_nonneg (z i-z j)]⟩

omit [DecidableEq ι] in
theorem monomial_price (p : ι × Option ι) (Z : E → ι → ℝ) {R L : ℝ}
    (hr : 0 ≤ R) (hl : 0 ≤ L) (dz : ContDiff ℝ K Z)
    (velocity : ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k Z u‖ ≤ R*L^k) :
    priced K u (L+L) ((1+R)^2*energy (Z u)) (fun w => monomial p (Z w)) := by
  have h := coordinate Z hr hl dz velocity
  have a : priced K u L ((1+R)*Real.sqrt (energy (Z u))) (fun w => p.2.elim 1 (Z w)) := by
    cases p.2 with
    | some i => exact h i
    | none =>
      have he : 1 ≤ Real.sqrt (energy (Z u)) := by
        simpa using Real.sqrt_le_sqrt (energy_one (Z u))
      exact relax (constant K u (1:ℝ)) le_rfl hl (norm_nonneg _) (by
        rw [norm_one]; exact one_le_mul_of_one_le_of_one_le (by linarith) he)
  have r := multiply (h p.1) a
  rw [← sq,mul_pow,Real.sq_sqrt (energy_pos _).le] at r
  exact r

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.count
#print axioms XuGap.KernelJets.monomial
#print axioms XuGap.KernelJets.count_nn
#print axioms XuGap.KernelJets.count_row
#print axioms XuGap.KernelJets.monomial_le
#print axioms XuGap.KernelJets.monomial_price
