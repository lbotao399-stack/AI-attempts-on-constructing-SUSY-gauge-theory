import PairGenerating
import AxialSelection

/-! # The angular mass in the unaveraged auxiliary field

The two members of each colour pair have the same chirality. Rotating
each component by half the angle gives opposite phases on the two chiral
sources, with the original orientation of the lower pair.
-/
set_option maxHeartbeats 750000
namespace Paper.Occupied
open Matrix Complex
noncomputable section
variable {N : ℕ+}

theorem pairedSource_axial (s : Lattice N × Fin 3 × Bool → ℂ) (θ : ℝ) :
    (siteRotation (N:=N) (θ/2))ᵀ * pairedSource (pairs N) s * siteRotation (θ/2) =
      pairedSource (pairs N) (fun p => s p *
        Complex.exp (I * θ * (if p.2.2 then 1 else -1 : ℂ))) := by
  have hc (p : Component N) : (chirality p : ℂ) =
      (if ((pairs N).symm p).1.2.2 then 1 else -1 : ℂ) := by
    obtain ⟨x,i,a⟩ := p
    fin_cases i <;> simp [pairs, chirality]
  have he (z : ℂ) : Complex.exp (I * ((θ/2:ℝ):ℂ) * z) *
      Complex.exp (I * ((θ/2:ℝ):ℂ) * z) = Complex.exp (I * θ * z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [axial_site, diagonal_transpose]
  ext p q
  simp only [pairedSource, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : ((pairs N).symm p).1 = ((pairs N).symm q).1
  · rw [hc p, hc q, h, ← he]
    ring
  · simp [pairing, h]

variable (cut : Lattice N) (U : GaugeField N)

/-- Axial covariance for arbitrary independent complex pair sources. -/
theorem pairGenerating_axial (hu : Regular U) (s : Lattice N × Fin 3 × Bool → ℂ) (θ : ℝ) :
    pairGenerating cut U (fun p => s p * Complex.exp (I * θ * (if p.2.2 then 1 else -1 : ℂ))) =
      Complex.exp (I * θ * latticeIndex cut U / 2) * pairGenerating cut U s := by
  rw [pairGenerating, pairGenerating, ← pairedSource_axial, ← gaussian_subst,
    fiber_rotation cut U hu, mul_div_assoc]
  rw [show I * ((θ/2:ℝ):ℂ) * latticeIndex cut U = I * θ * latticeIndex cut U / 2 by
    push_cast; ring]

def axialMass (z : ℂ) (θ : ℝ) : ℂ :=
  fiber cut U (subst (siteRotation (θ/2)) (gaussianOn (z • onSpin chargeConj))) /
    sigmaConstant N

theorem axialMass_pairGenerating (z : ℂ) (θ : ℝ) :
    axialMass cut U z θ = pairGenerating cut U
      (fun p => z * Complex.exp (I * θ * (if p.2.2 then 1 else -1 : ℂ))) := by
  have hc : pairedSource (pairs N) (fun _ => z) = z • onSpin (N:=N) chargeConj := by
    ext i j
    rw [pairedSource, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, charge_pairing]
    exact mul_comm _ _
  rw [axialMass, pairGenerating, gaussian_subst, ← hc, pairedSource_axial]

section
open Polynomial

/-- Polynomial continuation removes the real restriction m < 1 in sigma_mass. -/
theorem sigma_mass_complex (hu : Regular U) (z : ℂ) :
    fiber cut U (gaussianOn (z • onSpin chargeConj)) =
      sigmaConstant N * (massPoly cut U).eval₂ (algebraMap ℝ ℂ) z := by
  let F (i : ℕ) := (i.factorial:ℂ)⁻¹ * fiber cut U (form (onSpin chargeConj) ^ i)
  let P := ∑ i ∈ Finset.range (Fintype.card (Component N)+1), C (F i) * X^i
  have hP (w : ℂ) : P.eval w = fiber cut U (gaussianOn (w • onSpin chargeConj)) := by
    unfold P
    rw [eval_finsetSum]
    simp only [gaussianOn, chargeForm_smul, _root_.smul_pow, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_pow, eval_C, eval_X]
    unfold F
    ring
  have he : P = C (sigmaConstant N) * (massPoly cut U).map (algebraMap ℝ ℂ) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
    refine ((Set.Iio_infinite (1:ℝ)).image hi.injOn).mono ?_
    rintro _ ⟨m,hm,rfl⟩
    change P.eval (algebraMap ℝ ℂ m) = eval (algebraMap ℝ ℂ m) _
    rw [hP, eval_mul, eval_C, eval_map_apply]
    exact sigma_mass cut U hu m hm
  rw [← hP, he, eval_mul, eval_C, eval₂_eq_eval_map]

theorem axialMass_eq_complex (hu : Regular U) (z : ℂ) (θ : ℝ) :
    axialMass cut U z θ = Complex.exp (I * θ * latticeIndex cut U / 2) *
      (massPoly cut U).eval₂ (algebraMap ℝ ℂ) z := by
  rw [axialMass, fiber_rotation cut U hu, sigma_mass_complex cut U hu,
    mul_div_assoc, mul_div_cancel_left₀ _ sigmaConstant_ne]
  rw [show I * ((θ/2:ℝ):ℂ) * latticeIndex cut U = I * θ * latticeIndex cut U / 2 by
    push_cast; ring]

theorem axialMass_eq (hu : Regular U) (m θ : ℝ) :
    axialMass cut U m θ = Complex.exp (I * θ * latticeIndex cut U / 2) *
      Complex.ofReal ((massPoly cut U).eval m) := by
  have h := axialMass_eq_complex cut U hu (algebraMap ℝ ℂ m) θ
  rw [eval₂_eq_eval_map, eval_map_apply] at h
  exact h

theorem pairGenerating_angular_mass (hu : Regular U) (m θ : ℝ) :
    pairGenerating cut U (fun p =>
      if p.2.2 then (m:ℂ) * Complex.exp (I * θ) else (m:ℂ) * Complex.exp (-(I * θ))) =
      Complex.exp (I * θ * latticeIndex cut U / 2) * Complex.ofReal ((massPoly cut U).eval m) := by
  rw [← axialMass_eq cut U hu m θ, axialMass_pairGenerating]
  apply congrArg (pairGenerating cut U)
  funext p
  cases p.2.2 <;> simp

end
end
end Paper.Occupied
