import XuGap.SeaMeasurable
import XuGap.SeaMatch
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Measurable observation of a full spectral atom

A test sees the draw, the moving level and the complex contraction.
Taking the norm of an atom, binning and sharp masks are allowed. The
only restriction at a missing level is that zero must contribute zero.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace
namespace XuGap.Measured.Sea

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {u v : Ω → I → ℂ} {B G P : Ω → Matrix I I ℂ}

theorem row_meas (hu : Measurable u) (hp : Measurable P) :
    Measurable (fun z => u z ᵥ* P z) := by
  have h : Continuous (fun q : (I → ℂ) × Matrix I I ℂ => q.1 ᵥ* q.2) :=
    continuous_fst.matrix_vecMul continuous_snd
  exact h.measurable2 (c := fun a M => a ᵥ* M) hu hp

theorem column_meas (hg : Measurable G) (hv : Measurable v) :
    Measurable (fun z => G z *ᵥ v z) := by
  have h : Continuous (fun q : Matrix I I ℂ × (I → ℂ) => q.1 *ᵥ q.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact h.measurable2 (c := fun M b => M *ᵥ b) hg hv

theorem dot_meas (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z => u z ⬝ᵥ v z) := by
  have h : Continuous (fun q : (I → ℂ) × (I → ℂ) => q.1 ⬝ᵥ q.2) :=
    continuous_fst.matrix_dotProduct continuous_snd
  exact h.measurable2 (c := fun a b => a ⬝ᵥ b) hu hv

variable [DecidableEq I] (H : ∀ z, Heights (B z))
    {E : Type} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [BorelSpace E]

theorem observe_sum (hb : Measurable B) (hg : Measurable G)
    (hu : Measurable u) (hv : Measurable v) (φ : Ω → ℝ → ℂ → E)
    (hφ : ∀ (x : Ω → ℝ) (r : Ω → ℂ), Measurable x → Measurable r →
      Measurable (fun z => φ z (x z) (r z))) (hz : ∀ z x, φ z x 0 = 0) :
    Measurable (fun z => ∑ x ∈ (H z).points, φ z x (slice (H z) (G z) (u z) (v z) x)) := by
  apply spectral_sum H hb (fun z x Q => φ z x ((u z ᵥ* Q) ⬝ᵥ G z *ᵥ v z))
  · intro x Q hx hQ
    exact hφ x _ hx (dot_meas (row_meas hu hQ) (column_meas hg hv))
  · intro z x
    rw [Matrix.vecMul_zero,zero_dotProduct,hz]

#print axioms XuGap.Measured.Sea.row_meas
#print axioms XuGap.Measured.Sea.column_meas
#print axioms XuGap.Measured.Sea.dot_meas
#print axioms XuGap.Measured.Sea.observe_sum

end XuGap.Measured.Sea
