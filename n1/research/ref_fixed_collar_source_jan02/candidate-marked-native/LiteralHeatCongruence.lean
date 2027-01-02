import Paper.Symmetry
import Paper.Grassmann
import Paper.Target

/-! Candidate leaf; exact literal Wilson pairing and undivided all-source
heat congruence. No physical inverse or nonzero partition assumption. -/
namespace Paper.HeatCongruence
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

abbrev Γ : FieldOp N := onSpin gammaFive
abbrev C : FieldOp N := onSpin chargeConj
abbrev J : FieldOp N := Γ * C

theorem literal_wilson_pair :
    (hermitianWilson cut U)ᵀ * J = J * hermitianWilson cut U := by
  unfold J Γ C hermitianWilson
  rw [transpose_mul,spin_transpose,five_transpose,mul_assoc,
    ← mul_assoc (onSpin gammaFive) (onSpin gammaFive),
    spin_mul,five_sq,spin_one,one_mul,wilson_transpose,spin_mul,five_charge,
    ← mul_assoc,spin_mul,mul_assoc chargeConj,five_sq,mul_one]

theorem literal_cfc_pair (h : Regular U) (f : ℝ → ℝ) :
    (cfc f (hermitianWilson cut U))ᵀ * J =
      J * cfc f (hermitianWilson cut U) := by
  obtain ⟨p,hp⟩ := cfc_is_polynomial (hermitianWilson cut U)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut U h).1) f
  rw [hp, transpose_aeval]
  exact intertwine_aeval (literal_wilson_pair cut U) p

theorem literal_cfc_comm (h : Regular U) (f g : ℝ → ℝ) :
    cfc f (hermitianWilson cut U) * cfc g (hermitianWilson cut U) =
    cfc g (hermitianWilson cut U) * cfc f (hermitianWilson cut U) := by
  have hs := Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut U h).1
  obtain ⟨p,hp⟩ := cfc_is_polynomial (hermitianWilson cut U) hs f
  obtain ⟨q,hq⟩ := cfc_is_polynomial (hermitianWilson cut U) hs g
  rw [hp,hq,← map_mul, mul_comm p q,map_mul]

/-- Spectral compatibility reduces to the pointwise scalar equation on the
actual finite real spectrum; no continuous extension off that spectrum is needed. -/
theorem literal_cfc_sandwich (h : Regular U) (f k : ℝ → ℝ)
    (hv : ∀ x ∈ spectrum ℝ (hermitianWilson cut U), f x * k x * f x = 1) :
    cfc f (hermitianWilson cut U) * cfc k (hermitianWilson cut U) *
      cfc f (hermitianWilson cut U) = 1 := by
  let H := hermitianWilson cut U
  have hh : IsSelfAdjoint H :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut U h).1
  have hca : ∀ u : ℝ → ℝ, ContinuousOn u (spectrum ℝ H) :=
    fun u => H.finite_real_spectrum.continuousOn u
  change cfc f H * cfc k H * cfc f H = 1
  rw [← cfc_mul f k H (hca f) (hca k),
    ← cfc_mul (fun x => f x * k x) f H (hca _) (hca f),
    ← cfc_const_one ℝ H hh]
  exact cfc_congr hv

section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Only the true spectral identity B*t*B=1 is required; no commutation
with Gamma is made. -/
theorem matrix_congruence {G J S t B : Matrix n n ℂ} (r : ℂ)
    (hB : Bᵀ*J = J*B) (hS : B*S = S*B) (ht : B*t*B=1) :
    Bᵀ*((1/2:ℂ) • (J*(r • G+S*t)))*B =
      (1/2:ℂ) • (J*(S+r • (B*G*B))) := by
  rw [mul_smul_comm,smul_mul_assoc]
  congr 1
  calc
    Bᵀ*(J*(r • G+S*t))*B = J*(B*(r • G+S*t)*B) := by
      rw [← mul_assoc Bᵀ J,hB]
      simp only [mul_assoc]
    _ = J*(S+r • (B*G*B)) := by
      rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
      have hs : B*(S*t)*B = S := by
        calc
          B*(S*t)*B = (B*S)*t*B := by simp only [mul_assoc]
          _ = (S*B)*t*B := by rw [hS]
          _ = S*(B*t*B) := by simp only [mul_assoc]
          _ = S := by rw [ht,mul_one]
      rw [hs,add_comm]
end

/-- Literal target numerator identity, for every physical exterior polynomial,
including singular Gaussian matrix and arbitrary ordered coincident marks. -/
theorem literal_all_marks (A B : FieldOp N) (O : Grassmann N) :
    berezin (gaussian (Bᵀ*A*B) * subst B O) =
      det B * berezin (gaussian A * O) := by
  change berezinOn (gaussianOn (Bᵀ*A*B) * subst B O) =
    det B * berezinOn (gaussianOn A * O)
  rw [← gaussian_subst,← map_mul,berezin_subst]

/-- Heat correction at fixed spectral compatibility, keeping the true
all-source numerator and actual literal target orientation. -/
theorem literal_heat_marks
    (h : Regular U) (f g k : ℝ → ℝ) (r : ℂ) (O : Grassmann N)
    (ht : cfc f (hermitianWilson cut U) *
      cfc k (hermitianWilson cut U) * cfc f (hermitianWilson cut U)=1) :
    let B := cfc f (hermitianWilson cut U)
    let S := cfc g (hermitianWilson cut U)
    let t := cfc k (hermitianWilson cut U)
    berezin (gaussian ((1/2:ℂ) • (J*(S+r • (B*Γ*B)))) * subst B O) =
      det B * berezin (gaussian ((1/2:ℂ) • (J*(r • Γ+S*t))) * O) := by
  dsimp
  rw [← matrix_congruence r (literal_cfc_pair cut U h f)
    (literal_cfc_comm cut U h f g) ht]
  exact literal_all_marks _ _ _

end
end Paper.HeatCongruence
