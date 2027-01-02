import TargetThinSinglets.Split

/-! Variable fitted weights are permitted on the finite family of fixed separated words. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
variable {d h : ℝ} {j : ℕ}
theorem slow_prod {z : ℕ → ℝ} (hk : Tendsto z atTop atTop)
    {I : Type*} (s : Finset I) (f : I → ℕ → ℂ) (h : ∀ i, slow z (f i)) :
    slow z (fun n => ∏ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (slow.const hk (1:ℂ))
  | @insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (h a).mul ih

theorem slow_sum {z : ℕ → ℝ} (hk : Tendsto z atTop atTop)
    {I : Type*} (s : Finset I) (f : I → ℕ → ℂ) (h : ∀ i ∈ s, slow z (f i)) :
    slow z (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (slow.const hk (0:ℂ))
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi)) hk

theorem slow_far (hp : 0 < p m) (hh : 0 < h) (hb : X.Bounded c β')
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u)) (j : ℕ) :
    slow (fun n => (K m n : ℝ)) (part X c β' hp hh r j apart) := by
  classical
  unfold part
  refine slow_sum hk _ (term X c β' r) ?_
  intro v h
  have hsep := apart_separate X (mem_filter.mp h).2
  obtain ⟨C,hC⟩ := hb m _ hsep
  have hw : slow (fun n => (K m n : ℝ)) (fun n => X.value c β' m n (patched X v)) := by
    intro ε he
    filter_upwards [hC,exp_eventually hk he C] with n hn hn' using hn.trans hn'
  exact (slow_prod hk univ (fun i n => r n (v i).1 / 2)
    (fun i => by simp_rw [div_eq_mul_inv]; exact (hv _).mul (slow.const hk _))).mul hw

end
end TargetThinSinglets

#print axioms TargetThinSinglets.slow_prod
#print axioms TargetThinSinglets.slow_sum
#print axioms TargetThinSinglets.slow_far
