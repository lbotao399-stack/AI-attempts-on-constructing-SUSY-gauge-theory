import Mathlib

noncomputable section
open scoped BigOperators

namespace OriginalActualColumnProfileShift851

abbrev Multi := Fin 4 → ℕ

def total (γ : Multi) : ℕ := ∑ k, γ k

def e (ν : Fin 4) : Multi := Pi.single ν 1

theorem total_add (a b : Multi) : total (a+b) = total a + total b := by
  simp only [total, Pi.add_apply, Finset.sum_add_distrib]

theorem total_e (ν : Fin 4) : total (e ν) = 1 := by
  simp [e, total, Pi.single_apply]

variable {I J : Type*}

/-- Original Columns (6) in its equivalent (input profile index γ,
increment δ = α - γ) form. The finite kernel already contains the
physical M block, factorial multiplicity, and zero for ineligible fields.
Input keys and increment keys are the complete fixed original reading
rosters for this output weight. -/
def profileRead (s : Finset I) (t : Finset J) (γ : I → Multi)
    (δ : J → Multi) (c : ℂ) (K : I → J → ℂ)
    (v : I → ℂ) (α : Multi) : ℂ :=
  ∑ i ∈ s, ∑ j ∈ t, if γ i + δ j = α then c ^ total (γ i) * K i j * v i else 0

/-- Exact literal shift of one profile derivative, without moving a
derivative onto a separately fitted field. All unchanged kernel blocks,
signs and coefficients are held in K. -/
theorem profileRead_shift (s : Finset I) (t : Finset J) (γ : I → Multi)
    (δ : J → Multi) (c : ℂ) (K : I → J → ℂ) (v : I → ℂ)
    (α : Multi) (ν : Fin 4) :
    profileRead s t (fun i => γ i + e ν) δ c K v (α + e ν) =
      c * profileRead s t γ δ c K v α := by
  classical
  simp only [profileRead, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : γ i + e ν + δ j = α + e ν ↔ γ i + δ j = α := by
    rw [add_right_comm (γ i) (e ν) (δ j), add_left_inj]
  rw [if_congr he rfl rfl]
  by_cases h : γ i + δ j = α
  · simp only [h, if_true, total_add, total_e, pow_succ]
    ring
  · simp [h]

/-- Any output multi-index having no ν-derivative receives zero
from the shifted actual input roster. No omitted boundary term. -/
theorem profileRead_shift_zero (s : Finset I) (t : Finset J) (γ : I → Multi)
    (δ : J → Multi) (c : ℂ) (K : I → J → ℂ) (v : I → ℂ)
    (α : Multi) (ν : Fin 4) (ha : α ν = 0) :
    profileRead s t (fun i => γ i + e ν) δ c K v α = 0 := by
  classical
  unfold profileRead
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have h : γ i + e ν + δ j ≠ α := by
    intro bad
    have z := congrFun bad ν
    simp [e, Pi.add_apply, ha] at z
  simp [h]

/-- Eligibility of the original field read w'+|δ|≤w and old
total weight ≤W imply the raised profile output is eligible at W+1. -/
theorem shifted_total_weight (w w' W : ℕ) (γ δ : Multi) (ν : Fin 4)
    (hγ : w + total γ ≤ W) (hδ : w' + total δ ≤ w) :
    w' + total (γ + e ν + δ) ≤ W + 1 := by
  rw [total_add, total_add, total_e]
  omega

#print axioms total_add
#print axioms total_e
#print axioms profileRead_shift
#print axioms profileRead_shift_zero
#print axioms shifted_total_weight

end OriginalActualColumnProfileShift851
