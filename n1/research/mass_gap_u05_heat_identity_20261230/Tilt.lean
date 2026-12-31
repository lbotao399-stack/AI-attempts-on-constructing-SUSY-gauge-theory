import ThermalWords.LocalSign
import ThermalWords.PositiveLinks
import ThermalWords.Corrected

/-! The heat and corrected partition functions are strictly positive on each even box. No ratio is taken configuration by configuration. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}

def tilted (β u m : ℝ) (P : Config n → Obs n) :=
  linkRead β (fun U => softValue P u m U * (scalar U u:ℂ))

theorem tilted_heat (he : Even n) (P : Config n → Obs n) (β u : ℝ) :
    tilted β u 0 P = heatRead β u 0 P := (heat_eq he _ _ _).symm

theorem good_one (n : ℕ) [NeZero n] : (1 : Config n → Obs n) ∈ Good n := good_const _

theorem local_pos' (he : Even n) (U : Config n) (u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    0 < (softValue 1 u m U).re ∧ (softValue 1 u m U).im = 0 := by
  rw [local_one]
  exact ⟨local_pos he U u hm h1,local_im _ _ _⟩

theorem corrected_positive (he : Even n) (β u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ linkRead β (softValue (1 : Config n → Obs n) u m) = (t:ℂ) :=
  positive_links β (soft_continuous (good_one n) u m)
    (fun U => (local_pos' he U u hm h1).1) (fun U => (local_pos' he U u hm h1).2)

theorem tilted_positive (he : Even n) (β u : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ tilted β u m (1 : Config n → Obs n) = (t:ℂ) := by
  refine positive_links β ((soft_continuous (good_one n) u m).mul
    (Complex.continuous_ofReal.comp (ThermalWords.scalar_continuous n u))) ?_ ?_
  · intro U
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos (local_pos' he U u hm h1).1 (scalar_pos U u)
  · intro U
    simp only [Complex.mul_im,Complex.ofReal_im,(local_pos' he U u hm h1).2,
      mul_zero,zero_mul,add_zero]

theorem heat_positive_real (he : Even n) (β u : ℝ) :
    ∃ t : ℝ, 0 < t ∧ heatRead β u 0 (1 : Config n → Obs n) = (t:ℂ) := by
  rw [← tilted_heat he]
  exact tilted_positive he β u le_rfl zero_le_one

#print axioms ThermalWords.tilted
#print axioms ThermalWords.tilted_heat
#print axioms ThermalWords.good_one
#print axioms ThermalWords.local_pos'
#print axioms ThermalWords.corrected_positive
#print axioms ThermalWords.tilted_positive
#print axioms ThermalWords.heat_positive_real

end ThermalWords
end
