import TargetThinAnnihilator.Polynomial
import TargetThinAnnihilator.PreserveDecay

/-! A fixed centered list through degree q + m suffices for all the perturbation terms. Each extra pair costs at most a factor of two beyond the common bound. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
variable {ι : Type*} (s : Finset ι) (p : ι → List (Component N)) (b : ι → ℝ)
open TargetThinVolume
theorem extra_price (hc : IsCutoff c) {A : Observable N} (ha : Tame A)
    (h : represents s p b β c A) (hb : ∀ i ∈ s, 0 ≤ b i)
    {q m k : ℕ} (hq : ∀ i ∈ s, (p i).length ≤ q)
    {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ P : List (Component N), P.length ≤ q + m →
      centeredPrice β c P ≤ B * ‖vacuum N β c‖)
    {l : List (Component N)} (hl : l.length = 2*k) (hk : 2*k ≤ m) :
    variation β c (fun U => word l * A U) ≤
      ((∑ i ∈ s, b i) * (2^(q/2)*B)) * 2^k * ‖vacuum N β c‖ := by
  refine (variationSum s p b hc ha h l).trans ?_
  calc
    _ ≤ ∑ i ∈ s, b i * (2 ^ ((q + 2*k)/2) * (B * ‖vacuum N β c‖)) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hb i hi)
      apply fixed_price hc _ (by positivity)
      · exact fun P hp => hv P (hp.trans (Nat.add_le_add_left hk _))
      · rw [List.length_append, hl, Nat.add_comm]
        exact Nat.add_le_add_right (hq i hi) _
    _ = _ := by
      rw [← Finset.sum_mul, show (q+2*k)/2 = q/2+k by omega, pow_add]
      ring

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.extra_price
