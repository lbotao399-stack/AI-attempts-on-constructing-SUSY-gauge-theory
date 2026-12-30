import XuGap.ForwardBudget

/-!
# A forgotten bit answers a later question

The mass of the flag is one and the error after observing the bit is
two. This is a sharpness example for the general transfer inequality,
with no claim that a physical law realizes the extremum.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

def blind : ℝ → ℝ := fun _ => 0

theorem equal_record :
    DualBound ((Measure.dirac (0:ℝ)).map blind) ((Measure.dirac (1:ℝ)).map blind) 0 := by
  have hp : Measurable blind := measurable_const
  rw [Measure.map_dirac hp,Measure.map_dirac hp]
  intro f M _ _ _
  simp [blind]

theorem sharp_flag {ε : ℝ} :
    DualBound (Measure.dirac (0:ℝ)) (Measure.dirac (1:ℝ)) ε ↔ 2 ≤ ε := by
  constructor
  · intro h
    let f : ℝ → ℂ := fun x => if x = 0 then 1 else -1
    have hf : Measurable f := measurable_const.ite (measurableSet_singleton 0) measurable_const
    have hb : ∀ x, ‖f x‖ ≤ 1 := fun x => by
      by_cases hx : x = 0 <;> simp [f,hx]
    have h1 := h f 1 zero_le_one hf hb
    rw [integral_dirac,integral_dirac] at h1
    simpa [f,sub_neg_eq_add,one_add_one_eq_two] using h1
  · intro h
    have h0 : ∀ x : ℝ, blind x ∉ (Set.univ : Set ℝ) →
        id (Measure.dirac x) = id (Measure.dirac (blind x)) := fun _ hx => (hx trivial).elim
    have hu := (suffix_id ℝ).one_side (suffix_id ℝ) (show Measurable blind from measurable_const) MeasurableSet.univ
      h0 equal_record
    have ht : DualBound (Measure.dirac (0:ℝ)) (Measure.dirac (1:ℝ)) 2 := by
      have hp : Measurable blind := measurable_const
      simpa only [Measure.map_dirac hp,measureReal_univ_eq_one,mul_one,zero_add,id_eq] using hu
    intro f M hm hf hb
    exact (ht f M hm hf hb).trans (mul_le_mul_of_nonneg_left h hm)

#print axioms XuGap.Forward.blind
#print axioms XuGap.Forward.equal_record
#print axioms XuGap.Forward.sharp_flag

end XuGap.Forward
