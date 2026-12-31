import ChargeLimit.MassConverse
import ChargeLimit.MassStrong
import ChargeLimit.PressureGrowth

/-! For nonzero rows the comparison test is a scalar question on the
same bare sequence. In the sufficient direction the same window
works simultaneously for all words and all mixing matrices. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
variable {L : Regulators}

def HasWindow (L : Regulators) : Prop :=
  ∃ b B : ℝ, 1 ≤ b ∧ ∀ᶠ r in atTop,
    ratio (L.N r) (L.β r) L.c (window (L.N r) b) ≤ B

def Controlled (L : Regulators) (l : Fin k → Paper.Field) : Prop :=
  ∃ d : ℝ, 1 ≤ d ∧ ∀ᶠ r in atTop,
    estimate L l r ≤ d * bill (L.N r:ℝ) (L.Z r) l

theorem sufficient (hl : L.Scaling) (h : HasWindow L) (l : Fin k → Paper.Field) :
    Controlled L l := by
  obtain ⟨b,B,hb,hB⟩ := h
  refine ⟨max 1 (B*(b^2)^k),le_max_left _ _,?_⟩
  filter_upwards [hB] with r hr
  refine (window_upper (L.N r) (L.β r) hl.cutoff hb (L.Z r) l).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hr (by positivity)).trans (le_max_right _ _))
    (bill_nonneg (by positivity) _ _)

theorem window_iff (hl : L.Scaling) (hk : 0 < k) {l : Fin k → Paper.Field}
    (hz : ∀ᶠ r in atTop, 0 < bill (L.N r:ℝ) (L.Z r) l) :
    Controlled L l ↔ HasWindow L := by
  refine ⟨?_,fun h => sufficient hl h l⟩
  rintro ⟨d,hd,he⟩
  refine ⟨2*d,penalty k * (2*d),by linarith,?_⟩
  filter_upwards [Pressure.large hl,hz,he] with r hr hp hb
  exact window_necessary hr (L.β r) hl.cutoff hk hd hp hb

end ChargeLimit.MassBound
