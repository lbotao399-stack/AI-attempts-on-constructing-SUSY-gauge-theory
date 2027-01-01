import ChargeLimit.APSpin

/-! Shifting just one momentum label commutes with the antiperiodic seam convention. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker
open Dispersion (wave)

lemma dye_shift {f : Lattice N → ℂ} {τ : Lattice N → Lattice N}
    (M : Color) (hf : ∀ q x, f x * wave cut (frequency q) x =
      wave cut (frequency (τ q)) x) (p q : Lattice N) :
    slice cut (dye f M) p q = if p = τ q then prod 1 M else 0 := by
  have hh : hat cut (dye f M) = band τ (fun _ => prod 1 M) := by
    apply by_column
    rintro x ⟨s,a⟩ ⟨t,c⟩ q
    rw [dye,painted]
    simp only [Matrix.smul_apply,smul_eq_mul,Propagator.fourier,Prod.mk.injEq,prod,
      kroneckerMap_apply,Matrix.one_apply]
    rw [← hf]
    by_cases he : s = t
    · simp [he,mul_ite]
      ring
    simp [he]
  rw [slice,hh,band_eq]

lemma dye_add (f k : Lattice N → ℂ) (M : Color) :
    dye (fun x => f x + k x) M = dye f M + dye k M := by
  ext u v
  simp only [dye,paint,Matrix.of_apply,Matrix.add_apply,add_smul]
  split_ifs <;> simp

lemma dye_smul (a : ℂ) (f : Lattice N → ℂ) (M : Color) :
    dye (fun x => a * f x) M = a • dye f M := by
  ext u v
  simp only [dye,paint,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> simp [mul_assoc]

end ChargeLimit.Screening
