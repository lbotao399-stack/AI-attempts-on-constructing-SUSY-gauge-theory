import XuGap.MarkedHaar

/-!
# Explicit finite open patches

Specialize the indicator comparison of ActualAuxiliaryPatch to
the fine link law. The open patch and height are determined by
one value of the continuous density. No uniformity is built in.
-/

noncomputable section
open MeasureTheory Set
namespace XuGap

variable {n : ℕ} [NeZero n]

def aboveHalf (F : BoxGauge n → ℝ) (W : BoxGauge n) : Set (BoxGauge n) :=
  {U | F W / 2 < F U}

def patchMass (F : BoxGauge n → ℝ) (W : BoxGauge n) : ℝ :=
  F W / 2 * (boxHaar n (aboveHalf F W)).toReal

omit [NeZero n] in
theorem aboveHalf_open {F : BoxGauge n → ℝ} (hf : Continuous F) (W : BoxGauge n) :
    IsOpen (aboveHalf F W) := isOpen_lt continuous_const hf

theorem patchMass_pos {F : BoxGauge n → ℝ} {W : BoxGauge n}
    (hf : Continuous F) (h : 0 < F W) : 0 < patchMass F W := by
  have he : (aboveHalf F W).Nonempty := ⟨W,half_lt_self h⟩
  exact mul_pos (half_pos h) (ENNReal.toReal_pos
    ((aboveHalf_open hf W).measure_pos (boxHaar n) he).ne' (measure_ne_top _ _))

theorem patchMass_le {F : BoxGauge n → ℝ} (hf : Continuous F) (h : ∀ U, 0 ≤ F U)
    (W : BoxGauge n) : patchMass F W ≤ ∫ U, F U ∂boxHaar n := by
  have hs := (aboveHalf_open hf W).measurableSet
  have hi : Integrable ((aboveHalf F W).indicator (fun _ => F W / 2)) (boxHaar n) :=
    (integrable_const _).indicator hs
  have hm : (aboveHalf F W).indicator (fun _ => F W / 2) ≤ F := by
    intro U
    by_cases hu : U ∈ aboveHalf F W
    · rw [indicator_of_mem hu]
      exact le_of_lt hu
    · rw [indicator_of_not_mem hu]
      exact h U
  have he := integral_mono hi (hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) hm
  rw [integral_indicator hs, integral_const] at he
  simpa [patchMass, smul_eq_mul, mul_comm] using he

def PairBoundary.flat (b : PairBoundary) (n : ℕ) [NeZero n] : BoxGauge n :=
  match b with
  | .ap => 1
  | .magnetic => magneticBox n

theorem PairBoundary.flat_pos (b : PairBoundary) (hn : Even n) (β : ℝ) :
    0 < b.vac β (b.flat n) := by
  cases b
  · exact vacuumDensity_one_pos hn β
  · exact magneticVacuum_flat_pos hn β

end XuGap

#print axioms XuGap.aboveHalf_open
#print axioms XuGap.patchMass_pos
#print axioms XuGap.patchMass_le
#print axioms XuGap.PairBoundary.flat_pos
