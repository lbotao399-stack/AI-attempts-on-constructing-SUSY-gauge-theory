import XuGap.Sprint23ConnectedExclusion
import Mathlib.Analysis.Complex.Exponential

/-!
The exact finite scalar body of the actual post-Wick regular component gas
is Sprint23.gas on original full physical supports. This rescaling lemma
only receives the actual completed component hit bound; it does not prove
the numerical integrated component emitter.
-/
noncomputable section
namespace XuGap.ActualU03PhysicalComponentGasJan02
open Finset
open XuGap.Sprint23
open scoped BigOperators

variable {I V : Type*} [DecidableEq V]

def capBall (b : ℕ) : ℝ := (((2*b+1)^4 : ℕ) : ℝ)
def radius (b : ℕ) : ℝ := 1 / (4 * capBall b)

theorem capBall_pos (b : ℕ) : 0 < capBall b := by
  unfold capBall
  positivity

theorem capBall_ge_one (b : ℕ) : 1 ≤ capBall b := by
  unfold capBall
  exact_mod_cast (show 1 ≤ (2*b+1)^4 by
    have h : 0 < (2*b+1)^4 := by positivity
    omega)

theorem radius_pos (b : ℕ) : 0 < radius b := by
  unfold radius
  have h := capBall_pos b
  positivity

theorem radius_le_one (b : ℕ) : radius b ≤ 1 := by
  unfold radius
  have h := capBall_pos b
  apply (div_le_iff₀ (by positivity)).2
  linarith [capBall_ge_one b]

theorem radius_cost (b : ℕ) : 2 * radius b * capBall b ≤ 1 := by
  unfold radius
  have h := (capBall_pos b).ne'
  have he : 2 * (1 / (4 * capBall b)) * capBall b = (1:ℝ)/2 := by
    field_simp [h] <;> ring
  rw [he]
  norm_num

theorem full_support_weight (X : Finset V) (n b : ℕ)
    (hcard : (X.card : ℝ) ≤ capBall b * (n:ℝ)) :
    (1 + 2 * radius b)^X.card ≤ Real.exp (n:ℝ) := by
  have hu := (radius_pos b).le
  have h := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * radius b)
  have h' := mul_le_mul_of_nonneg_right (radius_cost b) (Nat.cast_nonneg n)
  have hcost : (X.card : ℝ) * (2 * radius b) ≤ n := by
    calc
      _ ≤ (capBall b * (n:ℝ)) * (2 * radius b) := h
      _ = (2 * radius b * capBall b) * (n:ℝ) := by ring
      _ ≤ 1 * (n:ℝ) := h'
      _ = (n:ℝ) := one_mul _
  calc
    _ ≤ (Real.exp (2 * radius b))^X.card :=
      pow_le_pow_left₀ (by positivity) (by
        simpa [add_comm] using Real.add_one_le_exp (2 * radius b)) _
    _ = Real.exp ((X.card:ℝ) * (2 * radius b)) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp_of_le hcost

/-- The complete actual component-supported budget: the physical support
is the *entire* queried support, and its certified connected cover is the
source of the exponential weight. -/
theorem actual_budget (X : I → Finset V) (cover : I → ℕ)
    (a : I → ℂ) (A : Finset I) (b : ℕ)
    (hcard : ∀ i ∈ A, ((X i).card:ℝ) ≤ capBall b * (cover i:ℝ))
    (hcap : ∀ x, (∑ i ∈ hits X A x, ‖a i‖ * Real.exp (cover i:ℝ)) ≤ radius b / 8) :
    ∀ x, budget X (radius b) a (hits X A x) ≤ radius b / 8 := by
  intro x
  apply le_trans _ (hcap x)
  unfold budget
  refine sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact full_support_weight (X i) (cover i) b (hcard i (Finset.mem_filter.mp hi).1)

theorem actual_regular_gas_unit (X : I → Finset V) (cover : I → ℕ)
    (a : I → ℂ) (A : Finset I) (b : ℕ)
    (hx : ∀ i ∈ A, (X i).Nonempty)
    (hcard : ∀ i ∈ A, ((X i).card:ℝ) ≤ capBall b * (cover i:ℝ))
    (hcap : ∀ x, (∑ i ∈ hits X A x, ‖a i‖ * Real.exp (cover i:ℝ)) ≤ radius b / 8) :
    IsUnit (gas X a A) ∧
      ∀ D : Finset V, ‖avoid X a A D‖ ≤ (1+radius b)^D.card := by
  have hb := actual_budget X cover a A b hcard hcap
  have hd : ∀ x, budget X (radius b) (a-a) (hits X A x) ≤ 0 * radius b / 8 := by
    intro x
    simp [budget]
  have e := connected_exclusion (radius_pos b).le (radius_le_one b) (le_refl (0:ℝ))
    hx hb hb hd
  exact ⟨e.1, fun D => (e.2.2 D).1⟩

end XuGap.ActualU03PhysicalComponentGasJan02
end
#print axioms XuGap.ActualU03PhysicalComponentGasJan02.full_support_weight
#print axioms XuGap.ActualU03PhysicalComponentGasJan02.actual_budget
#print axioms XuGap.ActualU03PhysicalComponentGasJan02.actual_regular_gas_unit
