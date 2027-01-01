import FrozenIntegral.Sums

/-! Each branch has its own local price for the interchange. Use the joint marked sum for the final estimate and keep the actual output multiplicities. -/
namespace XuGap.FrozenIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (turn regular successive)
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {U : Ω → Config m → ℂ}
variable {Out : Type} [Fintype Out] {F : Ω → Out → Config m → ℂ}
    {p : ℕ → ℝ≥0∞} (ν) [IsProbabilityMeasure ν]
variable {B : Type} [Fintype B] {H : Ω → B → Out → Config m → ℂ}
    {q : B → ℕ → ℝ≥0∞}
    (b : ∀ j, Along (point (fun ω => H ω j) (q j)) h V)

omit [Fintype B] in
include b ν in
theorem sum_measured (j : B) :
    Measurable (fun ω => ∑ i, values (fun θ => H θ j) h V ω i) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact (exchange ν (admitted (b j) i)).1.norm.ennreal_ofReal

include b in
theorem marked (w : B → ℝ≥0∞) {c : ℝ≥0∞}
    (price : ∀ ω, (∑ j, w j * ∑ i, values (fun θ => H θ j) h V ω i) ≤ c) :
    (∑ j, w j * ∑ i, ENNReal.ofReal ‖successive 1 (average ν (fun ω => H ω j) i) h V‖) ≤ c := by
  have z := integrate_price ν price
  rw [lintegral_finsetSum _ (f:=fun j ω => w j * ∑ i, values (fun θ => H θ j) h V ω i)
    (fun j _ => (sum_measured ν b j).const_mul _)] at z
  refine le_trans (Finset.sum_le_sum ?_) z
  intro j _
  rw [lintegral_const_mul _ (sum_measured ν b j)]
  exact mul_le_mul_right (sum_le ν (b j)) _

include b in
theorem rejoin (a : Along (point F p) h V)
    (eq : ∀ ω i, successive 1 (F ω i) h V = ∑ j, successive 1 (H ω j i) h V)
    (i : Out) :
    successive 1 (average ν F i) h V =
      ∑ j, successive 1 (average ν (fun ω => H ω j) i) h V := by
  simp only [average,(exchange ν (admitted a i)).2.2.2,eq]
  rw [integral_finsetSum _ (fun j _ => (exchange ν (admitted (b j) i)).2.1)]
  exact Finset.sum_congr rfl fun j _ => (exchange ν (admitted (b j) i)).2.2.2.symm

end
end XuGap.FrozenIntegral
#print axioms XuGap.FrozenIntegral.sum_measured
#print axioms XuGap.FrozenIntegral.marked
#print axioms XuGap.FrozenIntegral.rejoin
