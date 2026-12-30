import XuGap.SeaScan
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Summing a moving measurable reading over distinct heights

The cardinality may jump and the grid may be empty. The finite-depth
sums eventually equal the desired value at each draw, so no bound on
their size is needed for measurability.
-/

noncomputable section
open MeasureTheory Finset Filter Topology TopologicalSpace
namespace XuGap.Measured.Sea

variable {E : Type} [AddCommMonoid E]

def steps (f : ℝ → E) : ℕ → Finset ℝ → E
  | 0, _ => 0
  | k+1, t =>
    (if 0 ≤ lastPoint t then f (lastPoint t) else 0) + steps f k (omitLast t)

theorem steps_empty (f : ℝ → E) (k : ℕ) : steps f k ∅ = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [steps,if_neg (by simp [lastPoint]),omitLast,erase_empty,ih,zero_add]

theorem steps_total (t : Finset ℝ) (f : ℝ → E)
    (hr : ∀ x ∈ t, 0 ≤ x ∧ x ≤ 1) (k : ℕ) (hk : t.card ≤ k) :
    steps f k t = ∑ x ∈ t, f x := by
  induction k generalizing t with
  | zero =>
    have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    rw [e,steps_empty,sum_empty]
  | succ k ih =>
    rcases t.eq_empty_or_nonempty with he|⟨y,hy⟩
    · rw [he,steps_empty,sum_empty]
    have hl := (hr y hy).1.trans (last_ge _ hy)
    have hm := (last_or_empty t hr).mp hl
    rw [steps,if_pos hl,omitLast,ih _ (fun x hx => hr x (mem_of_mem_erase hx))
      (by rw [card_erase_of_mem hm];omega), add_sum_erase _ _ hm]

variable [MeasurableSpace E] [MeasurableAdd₂ E]
    {Ω : Type} [MeasurableSpace Ω] {s : Ω → Finset ℝ} {f : Ω → ℝ → E}

theorem steps_meas (h : Scan s)
    (hf : ∀ x : Ω → ℝ, Measurable x → Measurable (fun z => f z (x z))) (k : ℕ) :
    Measurable (fun z => steps (f z) k (s z)) := by
  induction k generalizing s with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [steps]
    exact (Measurable.ite (measurableSet_le measurable_const (last_meas h))
      (hf _ (last_meas h)) measurable_const).add (ih (scan_omit h))

theorem sum_meas [TopologicalSpace E] [PseudoMetrizableSpace E] [BorelSpace E]
    (h : Scan s) (hf : ∀ x : Ω → ℝ, Measurable x → Measurable (fun z => f z (x z))) :
    Measurable (fun z => ∑ x ∈ s z, f z x) := by
  apply measurable_of_tendsto_metrizable (steps_meas h hf)
  apply tendsto_pi_nhds.mpr
  intro z
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop (s z).card).mono
    fun k hk => (steps_total (s z) (f z) (h.range z) k hk).symm)

#print axioms XuGap.Measured.Sea.steps
#print axioms XuGap.Measured.Sea.steps_empty
#print axioms XuGap.Measured.Sea.steps_total
#print axioms XuGap.Measured.Sea.steps_meas
#print axioms XuGap.Measured.Sea.sum_meas

end XuGap.Measured.Sea
