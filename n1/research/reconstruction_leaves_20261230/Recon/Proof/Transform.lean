import Recon.Stmt.Tube
import GoT.Lib.Band
import SchwartzKernel.Points

/-! # Proof of `Transform`

The transform in all momenta at once, on the Euclidean copy `Pts E4 n` of `Fin n → E4`, divided by the constant between the two volumes. -/

noncomputable section

open scoped SchwartzMap InnerProductSpace GoT.FourierTransform Real
open MeasureTheory Filter Complex GoT GoT.Theory SchwartzKernel

/- `E4` itself keeps Mathlib's measurable structure. -/
attribute [local instance low] SchwartzKernel.instMeasurableSpacePts SchwartzKernel.instBorelSpacePts

namespace Recon.Proof

/-- The momenta, in the convention of Mathlib's transform, on the Euclidean copy. -/
def freqs (n : ℕ) : Pts E4 n ≃L[ℝ] (Fin n → E4) := (ee E4 n).trans (ContinuousLinearEquiv.piCongrRight fun _ => Band.freq.symm)

theorem freqs_apply {n : ℕ} (v : Pts E4 n) (j : Fin n) : freqs n v j = Band.freq.symm (v j) := rfl

theorem ofSym_apply (s : Test) (x : E4) : Band.ofSym s x = ∫ v, wave x v * s (Band.freq.symm v) := by
  rw [Band.ofSym, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  rfl

/-- The transform in all momenta. -/
def multi (n : ℕ) (κ : ℝ) : 𝓢(Fin n → E4, ℂ) →L[ℂ] 𝓢(Fin n → E4, ℂ) :=
  (κ : ℂ)⁻¹ • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee E4 n).symm ∘L FourierTransform.fourierInvCLM ℂ 𝓢(Pts E4 n, ℂ) ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (freqs n))

theorem multi_apply (n : ℕ) (κ : ℝ) (P : 𝓢(Fin n → E4, ℂ)) (x : Fin n → E4) :
    multi n κ P x = (κ : ℂ)⁻¹ * ∫ v : Pts E4 n, wave ((ee E4 n).symm x) v * P (freqs n v) := by
  change (κ : ℂ)⁻¹ * (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (freqs n) P)) ((ee E4 n).symm x) = _
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  rfl

end Recon.Proof

namespace Recon

open Proof

theorem transform : Transform := fun n => by
  obtain ⟨κ, κ0, hκ⟩ := exists_scale E4 n
  refine ⟨multi n κ, fun s P hP x => ?_⟩
  have h := hκ fun v => ∏ j, wave (x j) (v j) * s j (Band.freq.symm (v j))
  rw [integral_fintype_prod_eq_prod (Fin n) fun j (v : E4) => wave (x j) v * s j (Band.freq.symm v)] at h
  simp only [← ofSym_apply] at h
  have e : (fun v : Pts E4 n => wave ((ee E4 n).symm x) v * P (freqs n v)) =
      fun v => ∏ j, wave (x j) (ee E4 n v j) * s j (Band.freq.symm (ee E4 n v j)) := by
    funext v
    rw [hP, wave_pts, ← Finset.prod_mul_distrib]
    rfl
  rw [multi_apply, e, h, inv_mul_cancel_left₀ (by exact_mod_cast κ0.ne')]

example : Transform := transform

end Recon
