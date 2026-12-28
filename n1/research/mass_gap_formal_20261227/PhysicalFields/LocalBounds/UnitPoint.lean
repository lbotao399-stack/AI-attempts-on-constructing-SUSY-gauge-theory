import LocalBounds.UnitMotion
import XuGap.ScaledField

/-!
# Dilating a physical point, including its actual compressed matrices

The only infrared input here is a bound for one field at the origin.
The polynomial estimate above the unit cutoff is part of Point.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
variable {A : Point s} {Δ C : ℝ} {d : ℕ}

def Compose.pointLow (A : Point s) (Δ C : ℝ) : Prop :=
  0 ≤ Δ ∧ 0 ≤ C ∧ ∀ e ∈ Ioc (0:ℝ) 1, ‖A.block e‖ ≤ C * e^Δ

theorem Compose.point_growth (h : pointLow A Δ C) :
    FieldGrowth A.block Δ (C+A.cost) A.order where
  nonneg := h.1
  constant := add_nonneg h.2.1 A.nonneg
  low e he hu := (h.2.2 e ⟨he,hu⟩).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right A.nonneg) (by positivity))
  high e he := (A.bound (zero_lt_one.trans_le he)).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left h.2.1) (by have := zero_lt_one.trans_le he; positivity))

theorem Compose.scaled_form (h : pointLow A Δ C) (hd : Δ ≤ d) (hr : 1 ≤ r)
    (he : 0 < e) (u v : D) (hu : s.P (e/r) u = (u:H)) (hv : s.P (e/r) v = (v:H)) :
    ‖(↑(r^Δ) : ℂ) * A.form u v‖ ≤ (C+A.cost) * (1+e)^(d+A.order) * ‖u‖ * ‖v‖ := by
  have hp := div_pos he (zero_lt_one.trans_le hr)
  have h1 : s.cut.core hp.le u = u := Subtype.ext hu
  have h2 : s.cut.core hp.le v = v := Subtype.ext hv
  rw [← show ⟪(u:H),A.block (e/r) (v:H)⟫_ℂ = A.form u v by rw [A.matrix hp,h1,h2],
    ← inner_smul_right,← ContinuousLinearMap.smul_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm ((C+A.cost) * _),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_of_opNorm_le _ ((point_growth h).scaled hd hr he) v) (norm_nonneg _)

def Compose.unitPoint (h : pointLow A Δ C) (hd : Δ ≤ d) (hr : 1 ≤ r) :
    Point (unitSector s (zero_lt_one.trans_le hr)) where
  form := (↑(r^Δ) : ℂ) • A.form
  cost := C + A.cost
  order := d + A.order
  nonneg := add_nonneg h.2.1 A.nonneg
  poly _ he := scaled_form h hd hr he

theorem Compose.unit_point_block (h : pointLow A Δ C) (hd : Δ ≤ d) (hr : 1 ≤ r) (he : 0 < e) :
    (unitPoint h hd hr).block e = (↑(r^Δ) : ℂ) • A.block (e/r) := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [Point.matrix _ he,ContinuousLinearMap.smul_apply,inner_smul_right,
    A.matrix (div_pos he (zero_lt_one.trans_le hr))]
  rfl

#print axioms XuGap.Compose.point_growth
#print axioms XuGap.Compose.scaled_form
#print axioms XuGap.Compose.unit_point_block
end XuGap
