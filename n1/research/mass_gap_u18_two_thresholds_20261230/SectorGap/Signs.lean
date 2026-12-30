import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Opposite values on the retained set

In characteristic zero a centred scalar supported on the roots of
z² = ξ ≠ 0 has the symmetric two-point law. This concerns a scalar
observable only. There can be many sectors over each of its values.
-/

noncomputable section

open MeasureTheory Filter Set

namespace SectorGap

/-- Every function on the two values agrees with an affine function there.
No measurability assumption on the test on the complex plane is needed. -/
theorem root_law {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    {z : Λ → ℂ} (i : Integrable z μ) (centred : (∫ x, z x ∂μ) = 0)
    {v : ℂ} (nz : v ≠ 0) (sq : ∀ᵐ x ∂μ, z x ^ 2 = v ^ 2) (f : ℂ → ℂ) :
    Integrable (fun x => f (z x)) μ ∧ (∫ x, f (z x) ∂μ) = (f v + f (-v)) / 2 := by
  let b := (f v + f (-v)) / 2
  let d := (f v - f (-v)) / (2 * v)
  have aff : (fun x => b + d * z x) =ᵐ[μ] fun x => f (z x) := by
    filter_upwards [sq] with x hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with e | e <;>
      rw [e] <;> dsimp [b, d] <;> field_simp <;> ring
  have k := i.const_mul d
  refine ⟨((integrable_const b).add k).congr aff, ?_⟩
  rw [← integral_congr_ae aff, integral_add (integrable_const b) k,
    integral_const_mul, centred, mul_zero, add_zero]
  simp [integral_const, measureReal_def, b]

/-- In every conull set carrying the square identity, both signs occur.
Indices need not be atoms and no measurable choice of a vacuum is made. -/
theorem opposite {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    {z : Λ → ℂ} (i : Integrable z μ) (centred : (∫ x, z x ∂μ) = 0) {ξ : ℂ} (nz : ξ ≠ 0)
    {A : Set Λ} (full : ∀ᵐ x ∂μ, x ∈ A) (sq : ∀ x ∈ A, z x ^ 2 = ξ) :
    ∃ a ∈ A, ∃ b ∈ A, z a ≠ 0 ∧ z b = -z a ∧ z a ≠ z b ∧
      ∀ f : ℂ → ℂ, Integrable (fun x => f (z x)) μ ∧
        (∫ x, f (z x) ∂μ) = (f (z a) + f (z b)) / 2 := by
  obtain ⟨a, ha⟩ := full.exists
  have hv : z a ≠ 0 := by
    intro h
    apply nz
    rw [← sq a ha, h]
    simp
  have e : ∀ᵐ x ∂μ, z x ^ 2 = z a ^ 2 := full.mono fun x hx => (sq x hx).trans (sq a ha).symm
  have ex : ∃ b ∈ A, z b = -z a := by
    by_contra h
    have c : z =ᵐ[μ] fun _ => z a := by
      filter_upwards [e, full] with x hx hs
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_right fun r => h ⟨x, hs, r⟩
    rw [integral_congr_ae c] at centred
    exact hv (by simpa [integral_const, measureReal_def] using centred)
  obtain ⟨b, hb, eb⟩ := ex
  refine ⟨a, ha, b, hb, hv, eb, ?_, fun f => ?_⟩
  · intro h
    have eq : (2 : ℂ) * z a = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero, ← eb, h]
    exact hv ((mul_eq_zero.mp eq).resolve_left two_ne_zero)
  · rw [eb]
    exact root_law i centred hv e f

end SectorGap

#print axioms SectorGap.opposite
