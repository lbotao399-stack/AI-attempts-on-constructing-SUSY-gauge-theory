import Mathlib

/-! Positive quadratic forms and the Schur multipliers used on a cut. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {A B : ι → ι → ℝ}


def form (A : ι → ι → ℝ) (c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (c i * c j) * A i j

def Positive (A : ι → ι → ℝ) : Prop := ∀ c, 0 ≤ form A c

def Multiplier (A : ι → ι → ℝ) : Prop :=
  ∀ B, Positive B → Positive (fun i j => A i j * B i j)

theorem ones : Positive (fun _ _ : ι => (1 : ℝ)) := by
  intro c
  simpa [form, pow_two, Finset.sum_mul_sum] using sq_nonneg (∑ i, c i)

theorem Multiplier.positive (a : Multiplier A) : Positive A := by
  simpa using a _ ones

theorem rankOne (x : ι → ℝ) : Multiplier (fun i j => x i * x j) := by
  intro C h c
  convert h (fun i => x i * c i) using 1
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem constant {x : ℝ} (hx : 0 ≤ x) : Multiplier (fun _ _ : ι => x) := by
  simpa [← pow_two, Real.sq_sqrt hx] using rankOne (fun _ : ι => Real.sqrt x)

theorem Multiplier.add (a : Multiplier A) (b : Multiplier B) :
    Multiplier (fun i j => A i j + B i j) := by
  intro C h c
  simpa only [form,add_mul,mul_add,Finset.sum_add_distrib] using add_nonneg (a _ h c) (b _ h c)

theorem Multiplier.mul (a : Multiplier A) (b : Multiplier B) :
    Multiplier (fun i j => A i j * B i j) := by
  intro C h
  simpa only [mul_assoc] using a _ (b C h)

theorem Multiplier.pow (a : Multiplier A) (n : ℕ) :
    Multiplier (fun i j => A i j ^ n) := by
  induction n with
  | zero => simpa using (constant (ι := ι) (x := 1) zero_le_one)
  | succ n ih => simpa only [pow_succ] using ih.mul a

theorem multiplier_sum {κ : Type} (s : Finset κ) (x : κ → ι → ι → ℝ)
    (h : ∀ k ∈ s, Multiplier (x k)) : Multiplier (fun i j => ∑ k ∈ s, x k i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (ι := ι) (x := 0) le_rfl)
  | @insert k t hk ih =>
    simpa only [Finset.sum_insert hk] using
      (h k (Finset.mem_insert_self k t)).add (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

theorem multiplier_prod {κ : Type} (s : Finset κ) (x : κ → ι → ι → ℝ)
    (h : ∀ k ∈ s, Multiplier (x k)) : Multiplier (fun i j => ∏ k ∈ s, x k i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (ι := ι) (x := 1) zero_le_one)
  | @insert k t hk ih =>
    simpa only [Finset.prod_insert hk] using
      (h k (Finset.mem_insert_self k t)).mul (ih fun r hr => h r (Finset.mem_insert_of_mem hr))

#print axioms TwistedVacuum.form
#print axioms TwistedVacuum.Positive
#print axioms TwistedVacuum.Multiplier
#print axioms TwistedVacuum.ones
#print axioms TwistedVacuum.Multiplier.positive
#print axioms TwistedVacuum.rankOne
#print axioms TwistedVacuum.constant
#print axioms TwistedVacuum.Multiplier.add
#print axioms TwistedVacuum.Multiplier.mul
#print axioms TwistedVacuum.Multiplier.pow
#print axioms TwistedVacuum.multiplier_sum
#print axioms TwistedVacuum.multiplier_prod

end TwistedVacuum
end
