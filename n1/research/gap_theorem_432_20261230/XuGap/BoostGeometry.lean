import XuGap.SpatialRange
import XuGap.TransferKernel

/-!
# Xu C.2. Geometry of the boost of rapidity log(1/E)

In an adapted orthonormal frame the expanding null component
is the sum of components zero and three.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {E τ s j : ℝ}

def boostTime (E : ℝ) (k : Momentum) :=
  ((k 0 + k 3) / E + E*(k 0 - k 3)) / 2

def boostSpace (E : ℝ) (k : Momentum) : Spatial :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![k 1, k 2, ((k 0 + k 3) / E - E*(k 0 - k 3)) / 2]

def boostWidths (E τ : ℝ) : Fin 3 → ℝ := ![τ, τ, τ/E]

theorem boost_light (E : ℝ) (k : Momentum) :
    boostTime E k + boostSpace E k 2 = (k 0+k 3)/E ∧
    boostTime E k - boostSpace E k 2 = E*(k 0-k 3) := by
  change boostTime E k + ((k 0 + k 3) / E - E*(k 0 - k 3)) / 2 = _ ∧
    boostTime E k - ((k 0 + k 3) / E - E*(k 0 - k 3)) / 2 = _
  unfold boostTime
  constructor <;> ring

theorem boost_coeff (he : 0 < E) (he' : E ≤ 1) :
    0 ≤ 1/E-E ∧ 0 ≤ 1/E+E := by
  constructor
  · exact sub_nonneg.mpr (he'.trans ((one_le_div he).mpr he'))
  · positivity

theorem boost_band (he : 0 < E) (he' : E ≤ 1)
    {p : Momentum} (hc : |p 3| ≤ p 0) (hp : p 0 ≤ E) :
    0 ≤ boostTime E p ∧ boostTime E p ≤ 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  constructor
  · unfold boostTime
    have h : 0 ≤ p 0 + p 3 := by linarith
    have g : 0 ≤ p 0 - p 3 := by linarith
    positivity
  · have h := mul_le_mul_of_nonneg_left hr (boost_coeff he he').1
    have g := (div_le_one he).mpr hp
    unfold boostTime
    rw [div_eq_mul_inv _ E]
    rw [div_eq_mul_inv _ E] at g
    rw [one_div] at h
    linarith

theorem boost_box (he : 0 < E) (he' : E ≤ 1)
    {k : Momentum} (hk : ‖k‖ ≤ τ) : ∀ i, |boostSpace E k i| ≤ boostWidths E τ i := by
  have h (i : Fin 4) : |k i| ≤ τ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le k i).trans hk
  intro i
  fin_cases i
  · exact h 1
  · exact h 2
  · change |((k 0 + k 3) / E - E*(k 0 - k 3)) / 2| ≤ τ/E
    obtain ⟨a,b⟩ := boost_coeff he he'
    obtain ⟨u,v⟩ := abs_le.mp (h 0)
    obtain ⟨w,z⟩ := abs_le.mp (h 3)
    rw [one_div] at a b
    rw [div_eq_mul_inv _ E, div_eq_mul_inv τ E]
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left u a, mul_le_mul_of_nonneg_left w b]
    · linarith [mul_le_mul_of_nonneg_left v a, mul_le_mul_of_nonneg_left z b]

theorem boost_widths_pos (he : 0 < E) (ht : 0 < τ) : ∀ i, 0 < boostWidths E τ i := by
  intro i
  fin_cases i
  · exact ht
  · exact ht
  · exact div_pos ht he

theorem boost_weight (he : 0 < E) (j : ℝ) :
    (Real.exp (Real.log (1/E)*j))⁻¹ = E^j := by
  rw [one_div, Real.log_inv, neg_mul, Real.exp_neg, inv_inv, Real.rpow_def_of_pos he]

theorem boost_volume (he : 0 < E) (ht : 0 < τ) (j : ℝ) :
    E^j * √(boostWidths E τ 0 * boostWidths E τ 1 * boostWidths E τ 2) =
      E^(j+1) * (τ/E)^((3:ℝ)/2) := by
  change E^j * √(τ*τ*(τ/E)) = _
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul_self ht.le,
    show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add (div_pos ht he),
    Real.rpow_one,← Real.sqrt_eq_rpow,Real.rpow_add he,Real.rpow_one]
  field_simp

end XuGap
