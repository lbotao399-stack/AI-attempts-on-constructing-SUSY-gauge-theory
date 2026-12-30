import Mathlib.NumberTheory.Padics.PadicVal.Basic
import VacuumStress.Quadratic

/-! Each natural code has a positive share of all stages, even after an arbitrary finite delay. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000


def visit (a k : ℕ) : ℕ := 2^a * (2*k+1)

theorem visit_code (a k : ℕ) : padicValNat 2 (visit a k) = a := by
  rw [visit,padicValNat.mul (by positivity) (by positivity),padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2*k+1 by omega),add_zero]

theorem visit_ge (a k : ℕ) : k ≤ visit a k := by
  unfold visit
  exact (show k ≤ 2*k+1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem visit_inj (a N : ℕ) : Function.Injective (fun k => visit a (N+k)) := by
  intro i j h
  have h' := Nat.eq_of_mul_eq_mul_left (show 0 < 2^a by positivity) h
  omega

theorem visit_lt (a N n k : ℕ) (hn : 2^a * (4*N+2) < n) (hk : k ≤ n/(4*2^a)) :
    visit a (N+k) < n := by
  have h := (Nat.le_div_iff_mul_le (show 0 < 4*2^a by positivity)).mp hk
  have h' : 2 * visit a (N+k) = 2^a * (4*N+2) + k*(4*2^a) := by
    unfold visit
    ring
  omega

theorem visit_mass {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {ε : ℝ} (hε : 0 < ε)
    (a : ℕ) (h : ∀ᶠ k in atTop, ε ≤ w (visit a k)) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * (ε / (4*2^a)) ≤ ∑ l ∈ Finset.range n, w l := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (2^a * (4*N+2))] with n hn
  let m := n / (4*2^a) + 1
  let f := fun k => visit a (N+k)
  have hsub : (Finset.range m).image f ⊆ Finset.range n := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_range.mpr (visit_lt a N n k hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hn' : (n:ℝ) < 4*2^a*m := by
    exact_mod_cast (show n < 4*2^a*m from Nat.lt_mul_div_succ n (by positivity))
  calc
    _ ≤ (m:ℝ) * ε := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hn'.le hε.le]
    _ = ∑ _k ∈ Finset.range m, ε := by simp
    _ ≤ ∑ k ∈ Finset.range m, w (f k) :=
      Finset.sum_le_sum fun k _ => hN (N+k) (Nat.le_add_right N k)
    _ = ∑ l ∈ (Finset.range m).image f, w l :=
      (Finset.sum_image (visit_inj a N).injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => hw l

#print axioms XuGap.VacuumStress.visit
#print axioms XuGap.VacuumStress.visit_code
#print axioms XuGap.VacuumStress.visit_ge
#print axioms XuGap.VacuumStress.visit_inj
#print axioms XuGap.VacuumStress.visit_lt
#print axioms XuGap.VacuumStress.visit_mass

end XuGap.VacuumStress
