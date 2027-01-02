import TargetThinPolynomials.Atoms

/-! Scalar weights may depend on the gauge field. Sums over different catalogues use the largest degree and the sum of their costs. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
theorem costs.weight (ha : costs q B A) (z : Links N → ℂ) (hz : ∀ U, ‖z U‖ ≤ B') :
    costs q (B'*B) (fun U => z U • A U) := by
  have h := (costs.scalar z hz).mul ha
  rw [zero_add] at h
  have he : ((fun U => algebraMap ℂ (Grassmann N) (z U)) * A) = fun U => z U • A U := by
    funext U
    rw [Pi.mul_apply, Algebra.smul_def]
  exact he ▸ h

theorem costs.scale (ha : costs q B A) (z : ℂ) : costs q (‖z‖*B) (z • A) :=
  ha.weight (fun _ => z) (fun _ => le_rfl)

theorem costs.zero (q : ℕ) : costs (N := N) q 0 0 := by
  have h := costs.scalar (N := N) (B := 0) (fun _ => 0) (by simp)
  simp only [map_zero] at h
  exact h.weaken (Nat.zero_le _) le_rfl

theorem costs.one : costs (N := N) 0 1 1 := by
  have h := costs.scalar (N := N) (B := 1) (fun _ => 1) (by simp)
  simp only [map_one] at h
  exact h

theorem costs.sum {ι : Type*} (s : Finset ι) (f : ι → Observable N) (b : ι → ℝ)
    (h : ∀ i ∈ s, costs q (b i) (f i)) :
    costs q (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact costs.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).weaken (max_le le_rfl le_rfl) le_rfl

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.costs.weight
#print axioms TargetThinPolynomials.costs.scale
#print axioms TargetThinPolynomials.costs.zero
#print axioms TargetThinPolynomials.costs.one
#print axioms TargetThinPolynomials.costs.sum
