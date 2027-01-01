import SelectedVacua.Crossing

/-! Sharpness for the abstract recurrence lemma with strictly positive fractions. This example makes no claim about lattice partition functions. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SelectedVacua

open scoped Classical

def balance (B : Set ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 / ((n : ℝ)+2) + (1 - 2 * (1 / ((n : ℝ)+2))) * B.indicator 1 x

theorem balance_bounds (B : Set ℝ) (n : ℕ) (x : ℝ) :
    0 < balance B n x ∧ balance B n x < 1 := by
  have h : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have u : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  by_cases v : x ∈ B
  · simp only [balance,indicator_of_mem v,Pi.one_apply,mul_one]
    constructor <;> linarith
  simpa [balance,v] using And.intro h u

theorem balance_mean {B I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]
    (m : MeasurableSet B) (a : (volume.restrict I).real univ = 2 * (volume.restrict I).real B)
    (n : ℕ) : IntegrableOn (balance B n) I ∧
      (∫ x in I, balance B n x) = (volume.restrict I).real B := by
  have l : IntegrableOn (fun _ => 1/((n : ℝ)+2)) I := integrable_const _
  have r : IntegrableOn (B.indicator (1 : ℝ → ℝ)) I := (integrable_const _).indicator m
  refine ⟨l.add (r.const_mul _),?_⟩
  unfold balance
  rw [integral_add l (r.const_mul _), integral_const, integral_const_mul, integral_indicator_one m,
    a, smul_eq_mul]
  ring

theorem balance_support (B : Set ℝ) (x : ℝ) : Returns (balance B) (fun _ _ => 0) x ↔ x ∈ B := by
  constructor
  · rintro ⟨δ,p,t,u,a⟩
    obtain ⟨k,h⟩ := exists_nat_one_div_lt p
    by_contra d
    have z : 1 / ((t k : ℝ) + 2) < δ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by linarith [show (k : ℝ) ≤ t k by exact_mod_cast u.id_le k])) h
    exact (lt_asymm z) (by simpa [balance,d] using (a k).1)
  intro y
  refine ⟨1/4,by norm_num,id,strictMono_id,fun n => ⟨?_,by norm_num⟩⟩
  have u : 1 / ((n : ℝ)+2) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  simp only [id_eq,balance,indicator_of_mem y,Pi.one_apply,mul_one]
  linarith

end SelectedVacua

#print axioms SelectedVacua.balance_bounds
#print axioms SelectedVacua.balance_mean
#print axioms SelectedVacua.balance_support
