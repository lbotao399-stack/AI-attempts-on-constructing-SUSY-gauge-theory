import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Literal finite spectral calculus for the actual stationary mass
   metric and projected Gram root of original U08. The frame is the
   actual Hermitian numerical metric eigenframe; no full ambient
   inverse needed. Analytic kernel/read locality separate. -/
namespace OriginalActualProjectedMetricRoots
open scoped Matrix ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

def spectral (U : Matrix I I ℂ) (d : I → ℝ) : Matrix I I ℂ :=
  U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ

theorem spectral_mul (U : Matrix I I ℂ) (a b : I→ℝ) (hU : Uᴴ*U=1) :
    spectral U a * spectral U b = spectral U (fun i => a i*b i) := by
  unfold spectral
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal (fun i => (a i : ℂ))) (Matrix.diagonal (fun i => (b i : ℂ))),
    Matrix.diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem spectral_star (U : Matrix I I ℂ) (d : I→ℝ) :
    (spectral U d)ᴴ=spectral U d := by
  have hd : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ =
      Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
  unfold spectral
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hd, Matrix.mul_assoc]

noncomputable def actualMassRoot (U : Matrix I I ℂ) (lam : I → ℝ) :=
  spectral U (fun i => Real.sqrt (lam i))

theorem actual_mass_root (U : Matrix I I ℂ) (lam : I→ℝ) (hU : Uᴴ*U=1)
    (hlam : ∀ i, 0≤lam i) :
    actualMassRoot U lam * actualMassRoot U lam = spectral U lam := by
  unfold actualMassRoot
  rw [spectral_mul U _ _ hU]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hlam i)

theorem actual_mass_root_star (U : Matrix I I ℂ) (lam : I→ℝ) :
    (actualMassRoot U lam)ᴴ=actualMassRoot U lam := spectral_star _ _

def bandMask (keep : I → Bool) (i : I) : ℝ :=
  if keep i then 1 else 0
noncomputable def inverseRootWeight (lam : I→ℝ) (keep : I→Bool) (i : I) : ℝ :=
  if keep i then (Real.sqrt (lam i))⁻¹ else 0
noncomputable def actualProjectedInverseRoot (U : Matrix I I ℂ) (lam : I→ℝ) (keep : I→Bool) :=
  spectral U (inverseRootWeight lam keep)

theorem actual_band_projector (U : Matrix I I ℂ) (keep : I→Bool) (hU : Uᴴ*U=1) :
    spectral U (bandMask keep)*spectral U (bandMask keep)=spectral U (bandMask keep) := by
  rw [spectral_mul U _ _ hU]
  congr 1
  funext i
  cases h : keep i <;> simp [bandMask,h]

theorem actual_band_star (U : Matrix I I ℂ) (keep : I→Bool) :
    (spectral U (bandMask keep))ᴴ=spectral U (bandMask keep) := spectral_star _ _

theorem actual_inverse_root_star (U : Matrix I I ℂ) (lam : I→ℝ) (keep : I→Bool) :
    (actualProjectedInverseRoot U lam keep)ᴴ=actualProjectedInverseRoot U lam keep :=
  spectral_star _ _

theorem actual_projected_inverse_root_gram (U : Matrix I I ℂ) (lam : I→ℝ)
    (keep : I→Bool) (hU : Uᴴ*U=1) (hlam : ∀ i, keep i=true → 0<lam i) :
    actualProjectedInverseRoot U lam keep * spectral U lam *
      actualProjectedInverseRoot U lam keep = spectral U (bandMask keep) := by
  unfold actualProjectedInverseRoot
  rw [spectral_mul U _ _ hU,spectral_mul U _ _ hU]
  congr 1
  funext i
  cases h : keep i with
  | false => simp [inverseRootWeight,bandMask,h]
  | true =>
    simp only [inverseRootWeight,bandMask,h,if_true]
    have hs : 0<Real.sqrt (lam i) := Real.sqrt_pos.2 (hlam i h)
    calc
      _ = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i)*Real.sqrt (lam i)) *
          (Real.sqrt (lam i))⁻¹ := by rw [Real.mul_self_sqrt (hlam i h).le]
      _ = 1 := by field_simp [hs.ne']

/-- Actual positive Hermitian numerical matrix, not an arbitrary
    separately chosen root. -/
theorem actual_psd_mass_root_exists (W : Matrix I I ℂ) (hW : W.PosSemidef) :
    ∃ A : Matrix I I ℂ, Aᴴ=A ∧ A*A=W := by
  let U : Matrix I I ℂ := hW.1.eigenvectorUnitary.val
  let lam : I→ℝ := hW.1.eigenvalues
  have hU : Uᴴ*U=1 := hW.1.eigenvectorUnitary.property.1
  have hspec : W=spectral U lam := hW.1.spectral_theorem
  exact ⟨actualMassRoot U lam, actual_mass_root_star U lam,
    (actual_mass_root U lam hU (hW.eigenvalues_nonneg)).trans hspec.symm⟩

/-- The projected root uses the support of the actual positive
    numerical G, and may bind to its physical band P from a
    restricted left inverse, not an ambient inverse. -/
theorem actual_psd_projected_inverse_root (G P R : Matrix I I ℂ)
    (hG : G.PosSemidef) (hPG : P*G=G) (hRG : R*G=P) :
    ∃ B : Matrix I I ℂ, Bᴴ=B ∧ B*G*B=P := by
  let U : Matrix I I ℂ := hG.1.eigenvectorUnitary.val
  let lam : I→ℝ := hG.1.eigenvalues
  let keep : I→Bool := fun i => decide (0<lam i)
  let P' := spectral U (bandMask keep)
  let B := actualProjectedInverseRoot U lam keep
  have hU : Uᴴ*U=1 := hG.1.eigenvectorUnitary.property.1
  have hspec : G=spectral U lam := hG.1.spectral_theorem
  have hk : ∀ i, keep i=true → 0<lam i := by
    intro i h
    exact of_decide_eq_true h
  have hB : B*G*B=P' := by
    rw [hspec]
    exact actual_projected_inverse_root_gram U lam keep hU hk
  have hBG : B*G=G*B := by
    dsimp [B,actualProjectedInverseRoot]
    rw [hspec, spectral_mul U _ _ hU, spectral_mul U _ _ hU]
    congr 1
    funext i
    exact mul_comm _ _
  have hGP' : G*P'=G := by
    rw [hspec]
    dsimp [P']
    rw [spectral_mul U _ _ hU]
    congr 1
    funext i
    by_cases hi : 0<lam i
    · simp [bandMask,keep,hi]
    · have he : lam i=0 := le_antisymm (le_of_not_gt hi) (hG.eigenvalues_nonneg i)
      simp [he]
  have hPP' : P*P'=P := by rw [← hRG,Matrix.mul_assoc,hGP']
  have hPP'' : P*P'=P' := by
    rw [← hB, hBG, ← Matrix.mul_assoc P (G*B) B, ← Matrix.mul_assoc P G B, hPG]
  exact ⟨B,actual_inverse_root_star U lam keep,hB.trans (hPP''.symm.trans hPP')⟩

#print axioms spectral_mul
#print axioms spectral_star
#print axioms actual_mass_root
#print axioms actual_mass_root_star
#print axioms actual_band_projector
#print axioms actual_band_star
#print axioms actual_inverse_root_star
#print axioms actual_projected_inverse_root_gram
#print axioms actual_psd_mass_root_exists
#print axioms actual_psd_projected_inverse_root
end OriginalActualProjectedMetricRoots
