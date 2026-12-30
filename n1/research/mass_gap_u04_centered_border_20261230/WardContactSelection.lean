import XuGap.WardContactAxial
import XuGap.WardContactOrdering
import XuGap.WardContactBorder
import XuGap.OverlapIndex

/-!
# Exact massless selection of the physical overlap index

No hypothesis about absence or minimal multiplicity of zero modes.
Only the enlarged determinant is inverted, and only in the nonzero case.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualFilledCenteredNative948
namespace XuGap.WardContact

variable {k : ℕ} (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (f : Fin k → r.slots → ℂ)

theorem index_trace (ha : gaugeDensity r.beta U ≠ 0)
    (R : Matrix (Fin k) (Fin k) ℂ) (hf : Matrix.of f * chir = Rᵀ * Matrix.of f)
    (h : LatticeGap.berezin U 0 (centered (List.ofFn f)) ≠ 0) :
    (indexValue r U:ℂ) = R.trace := by
  have hs := pow_ne_zero 2 h
  rw [centered_border r.beta U 0 f r.geometry.even ha le_rfl,auxiliary_det] at hs
  rw [← axial_index r U ha]
  exact axial_trace ha _ _ hf hs

theorem index_sum (ha : gaugeDensity r.beta U ≠ 0)
    (s : Fin k → ℤ) (hf : ∀ i, f i ᵥ* chir = (s i:ℂ) • f i)
    (h : LatticeGap.berezin U 0 (centered (List.ofFn f)) ≠ 0) :
    indexValue r U = ∑ i, s i := by
  have he : Matrix.of f * chir = (Matrix.diagonal fun i => (s i:ℂ))ᵀ * Matrix.of f := by
    ext i j
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul,Matrix.mul_apply_eq_vecMul]
    exact congrFun (hf i) j
  have ht := index_trace r U f ha _ he h
  rw [Matrix.trace_diagonal] at ht
  exact_mod_cast ht

theorem charge_support (s : Fin k → ℤ) (hf : ∀ i, f i ᵥ* chir = (s i:ℂ) • f i) :
    (gaugeDensity r.beta U:ℂ) * LatticeGap.berezin U 0 (centered (List.ofFn f)) =
      if indexValue r U = ∑ i, s i then
        (gaugeDensity r.beta U:ℂ) * LatticeGap.berezin U 0 (centered (List.ofFn f))
      else 0 := by
  split
  · rfl
  next h =>
    by_cases ha : gaugeDensity r.beta U = 0
    · simp [ha]
    exact mul_eq_zero_of_right _ (Classical.byContradiction fun hw => h (index_sum r U f ha s hf hw))

#print axioms XuGap.WardContact.index_trace
#print axioms XuGap.WardContact.index_sum
#print axioms XuGap.WardContact.charge_support

end XuGap.WardContact
