import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace D06R126Clock

/-- Simultaneous orientation and projector exchange preserves the opposite Wilson hop. -/
theorem reverse_hop {R : Type*} [Ring R] (Pm Pp Tm Tp : R) :
    Pp * Tp + Pm * Tm = Pm * Tm + Pp * Tp := by exact add_comm _ _

/-- The spin-scalar complete anticommutator is odd when the spin-time factor flips. -/
theorem time_odd {R : Type*} [Ring R] (V H : R) :
    V * (-H) + (-H) * V = -(V * H + H * V) := by noncomm_ring

/-- The mean cannot hide in a thin low-clock region when the odd-slab envelope holds. -/
theorem hard_absorb {m hard f C : ℝ} (hm : 0 ≤ m)
    (h : m ≤ hard + f*C*m) (hc : f*C ≤ 1/2) : m ≤ 2*hard := by
  have hh := mul_le_mul_of_nonneg_right hc hm
  linarith

theorem hard_dominates {a m hard C : ℝ} (_hm : 0 ≤ m) (hC : 0 ≤ C)
    (h : a ≤ C*m) (hb : m ≤ 2*hard) :
    a ≤ 2*C*hard := by
  calc
    a ≤ C*m := h
    _ ≤ C*(2*hard) := mul_le_mul_of_nonneg_left hb hC
    _ = 2*C*hard := by ring

theorem shift_abs_upper {H M : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ H+M) :
    |H| ≤ (H+M)+M := abs_le.mpr ⟨by linarith, by linarith⟩

theorem all_bin_budget {A hard M C : ℝ} (_hC : 0 ≤ C)
    (hA : A ≤ 2*C*(hard+M)) :
    A+M ≤ 2*C*hard+(2*C+1)*M := by
  linarith

/-- A positive strict band with DC weight at least k/W has a raw weight budget. -/
theorem raw_band {ι : Type*} (s : Finset ι) (w dc : ι → ℝ)
    (W k D : ℝ) (hW : 0 < W) (_hk : 0 < k)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hd : ∀ i ∈ s, k ≤ W * dc i)
    (hD : (∑ i ∈ s, dc i*w i) ≤ D) :
    k*(∑ i ∈ s, w i) ≤ W*D := by
  calc
    k*(∑ i ∈ s, w i) = ∑ i ∈ s, k*w i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, (W*dc i)*w i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (hw i hi)
    _ = W*(∑ i ∈ s, dc i*w i) := by rw [Finset.mul_sum]; simp [mul_assoc]
    _ ≤ W*D := mul_le_mul_of_nonneg_left hD (le_of_lt hW)

theorem spacetime_budget {A C U W t : ℝ} (hU : 0 ≤ U)
    (h : A ≤ C*(W^3+W*t)) :
    U*A ≤ C*(U*W^3+U*W*t) := by
  calc
    U*A ≤ U*(C*(W^3+W*t)) := mul_le_mul_of_nonneg_left h hU
    _ = C*(U*W^3+U*W*t) := by ring

#print axioms reverse_hop
#print axioms time_odd
#print axioms hard_absorb
#print axioms hard_dominates
#print axioms shift_abs_upper
#print axioms all_bin_budget
#print axioms raw_band
#print axioms spacetime_budget
end D06R126Clock
