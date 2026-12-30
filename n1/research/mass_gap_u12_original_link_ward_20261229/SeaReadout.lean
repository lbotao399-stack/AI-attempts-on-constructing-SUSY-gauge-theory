import XuGap.SeaObservable
import XuGap.SeaSupport
import XuGap.SeaMarked

/-!
# Measurable physical sums on the same gauge draw

The occurrence of the fine contact can be chosen separately for each
line. The statistic can depend on the gauge configuration. Zero is the
value assigned outside the admitted set.
-/

noncomputable section
open MeasureTheory TopologicalSpace
open scoped Matrix BigOperators Classical
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] {β : ℝ}

section
variable {E : Type} [Zero E]

def onSupport (f : supportSet n β → E) (U : Config n) :=
  if hu : U ∈ supportSet n β then f ⟨U,hu⟩ else 0

theorem support_value (f : supportSet n β → E) (U : Config n) (ha : gaugeDensity β U ≠ 0) :
    onSupport f U = f ⟨U,ha⟩ := by
  rw [onSupport,dif_pos (show U ∈ supportSet n β from ha)]

theorem support_meas [MeasurableSpace E] {f : supportSet n β → E} (h : Measurable f) :
    Measurable (onSupport f) :=
  h.dite (measurable_const (a := (0:E))) (support_open β).measurableSet

end

omit [NeZero n] in
theorem dual_meas {Ω : Type} [MeasurableSpace Ω] {v : Ω → Slot n → ℂ}
    (hv : Measurable v) : Measurable (fun z => dualRow (v z)) :=
  column_meas measurable_const hv

variable {m : ℝ}

theorem observed {E : Type} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [BorelSpace E] (β : ℝ) (hm : 0 < m)
    (u v : Config n → Slot n → ℂ) (hu : Measurable u) (hv : Measurable v)
    (fine : Bool) (φ : Config n → ℝ → ℂ → E)
    (hφ : ∀ (x : supportSet n β → ℝ) (r : supportSet n β → ℂ), Measurable x → Measurable r →
      Measurable (fun z => φ z.val (x z) (r z))) (hz : ∀ z x, φ z x 0 = 0) :
    Measurable (onSupport (fun z : supportSet n β =>
      ∑ x ∈ (supportGrid β z).points,
        φ z.val x (marked z.val (supportGrid β z) (u z.val) (v z.val) m fine x))) := by
  apply support_meas
  apply spectral_sum (supportGrid β) (square_cont β).measurable
    (fun z x P => φ z.val x ((1-(m:ℂ)) * ((u z.val ᵥ* P) ⬝ᵥ
      green z.val m *ᵥ dualRow (v z.val)) +
      if fine then (u z.val ᵥ* P) ⬝ᵥ (1:Op n) *ᵥ dualRow (v z.val) else 0))
  · intro x P hx hp
    apply hφ _ _ hx
    have r := row_meas (hu.comp measurable_subtype_coe) hp
    have d := dual_meas (hv.comp (measurable_subtype_coe (p := fun U => U ∈ supportSet n β)))
    apply (measurable_const.mul (dot_meas r (column_meas (green_cont β hm).measurable d))).add
    cases fine
    · exact measurable_const
    · exact dot_meas r (column_meas measurable_const d)
  · intro z x
    simp [Matrix.vecMul_zero,hz]

#print axioms XuGap.Measured.Sea.onSupport
#print axioms XuGap.Measured.Sea.support_value
#print axioms XuGap.Measured.Sea.support_meas
#print axioms XuGap.Measured.Sea.dual_meas
#print axioms XuGap.Measured.Sea.observed

end XuGap.Measured.Sea
