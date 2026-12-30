import TwistedVacuum.Series

/-! Real kernels tested on every finite list. Symmetry is retained separately. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {Z : Type} {K L : Z → Z → ℝ}


structure Tested (K : Z → Z → ℝ) : Prop where
  swap : ∀ x y, K x y = K y x
  pos : ∀ {ι : Type} [Fintype ι] (x : ι → Z), Positive (fun i j => K (x i) (x j))

theorem Tested.add (h : Tested K) (k : Tested L) : Tested (fun x y => K x y + L x y) where
  swap x y := by rw [h.swap x y, k.swap x y]
  pos x c := by
    simpa only [form,mul_add,Finset.sum_add_distrib] using add_nonneg (h.pos x c) (k.pos x c)

theorem Tested.scale (h : Tested K) {a : ℝ} (ha : 0 ≤ a) :
    Tested (fun x y => a * K x y) where
  swap x y := by rw [h.swap x y]
  pos x := constant ha _ (h.pos x)

theorem tested_sum {ι : Type} (s : Finset ι) (M : ι → Z → Z → ℝ)
    (h : ∀ i, Tested (M i)) : Tested (fun x y => ∑ i ∈ s, M i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun x c => by simp [form]⟩
  | @insert a t ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem tested_limit {M : ℕ → Z → Z → ℝ} (h : ∀ n, Tested (M n))
    (ht : ∀ x y, Tendsto (fun n => M n x y) atTop (𝓝 (K x y))) : Tested K where
  swap x y := tendsto_nhds_unique (ht x y)
    ((ht y x).congr' (Eventually.of_forall fun n => (h n).swap y x))
  pos x c := ge_of_tendsto (tendsto_form c (K := fun n i j => M n (x i) (x j))
    fun i j => ht (x i) (x j)) (Eventually.of_forall fun n => (h n).pos x c)

theorem tested_re (f : Z → ℂ) : Tested (fun x y => (f x * star (f y)).re) := by
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add]
  exact ⟨fun _ _ => by ring, fun x =>
    ((rankOne (fun i => (f (x i)).re)).add (rankOne (fun i => (f (x i)).im))).positive⟩

#print axioms TwistedVacuum.Tested
#print axioms TwistedVacuum.Tested.add
#print axioms TwistedVacuum.Tested.scale
#print axioms TwistedVacuum.tested_sum
#print axioms TwistedVacuum.tested_limit
#print axioms TwistedVacuum.tested_re

end TwistedVacuum
end
