import D4Bridge.SpinFrequency

/-! Geometric moments determine every reweighting that is constant on each frequency. Repeated values are allowed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {I : Type}

theorem frequency_sum (s : Finset I) (r : I → ℂ) (a : ℂ) (v : I → V) (x : V)
    (m : ∀ n : ℕ, (∑ i ∈ s, r i ^ n • v i) = a ^ n • x)
    (f : ℂ → ℂ) : ∑ i ∈ s, f (r i) • v i = f a • x := by
  induction s using Finset.induction_on generalizing v x f with
  | empty =>
    have e : x = 0 := by simpa using (m 0).symm
    simp [e]
  | @insert i s hi ih =>
    let w : I → V := fun j => (r j - r i) • v j
    let y := (a - r i) • x
    have q (n : ℕ) : (∑ j ∈ s, r j ^ n • w j) = a ^ n • y := by
      have e : ∑ j ∈ insert i s, r j ^ n • w j = a ^ n • y := by
        simp only [w,y,smul_smul,mul_sub,← pow_succ]
        simp only [sub_smul,Finset.sum_sub_distrib]
        rw [m (n+1)]
        have t : (∑ j ∈ insert i s, (r j ^ n * r i) • v j) =
            (a ^ n * r i) • x := by
          simp_rw [mul_comm _ (r i),← smul_smul,← Finset.smul_sum,m n]
        rw [t]
      simpa [Finset.sum_insert hi,w] using e
    let g := fun b : ℂ => (f b - f (r i)) / (b - r i)
    have d (b : ℂ) : g b * (b - r i) = f b - f (r i) := by
      by_cases e : b = r i
      · simp [e]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr e)
    have h := ih w y q g
    have z : (∑ j ∈ insert i s, g (r j) • w j) = g a • y := by
      rw [Finset.sum_insert hi,h]
      simp [w]
    simp only [w,y,smul_smul,d] at z
    simp only [sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum] at z
    have a₀ : (∑ j ∈ insert i s, v j) = x := by simpa using m 0
    rw [a₀] at z
    exact sub_left_inj.mp z

#print axioms XuGap.NativeSchwartz.frequency_sum
end XuGap.NativeSchwartz
