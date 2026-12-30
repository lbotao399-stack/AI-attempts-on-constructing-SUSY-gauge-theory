import Paper.Target
import Mathlib.Analysis.Calculus.ContDiff.WithLp

open Matrix Complex MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap
namespace Paper.TargetDonor

noncomputable section
def wick (μ : Fin 4) : ℂ := if μ = 3 then -Complex.I else 1

theorem gamma_wick (μ : Fin 4) :
    diracGamma μ = (Complex.I * wick μ) • gamma μ := by
  by_cases h : μ = 3
  · simp [diracGamma, wick, h, Complex.I_mul_I]
  · simp [diracGamma, wick, h]

theorem strength_timeFactor (ρ σ α : Fin 4) :
    timeFactor (.strength ρ σ α) = wick ρ * wick σ := rfl

theorem gamma_pair_wick (ρ σ : Fin 4) :
    diracGamma ρ * diracGamma σ =
      -(wick ρ * wick σ) • (gamma ρ * gamma σ) := by
  rw [gamma_wick, gamma_wick, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul]

theorem gamma_triple_wick (ρ σ μ : Fin 4) :
    diracGamma ρ * diracGamma σ * diracGamma μ =
      (-(Complex.I) * wick μ * (wick ρ * wick σ)) •
        (gamma ρ * gamma σ * gamma μ) := by
  rw [gamma_pair_wick, gamma_wick, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

def timeLine (s : ℝ) : Space :=
  WithLp.toLp 2 (Fin.snoc (fun _ : Fin 3 => (0 : ℝ)) s)

def spatialSlice (s : ℝ) (y : Fin 3 → ℝ) : Space :=
  WithLp.toLp 2 (Fin.snoc y s)

theorem snoc_three (y : Fin 3 → ℝ) (s : ℝ) :
    (Fin.snoc y s : Fin 4 → ℝ) 3 = s := by
  exact Fin.snoc_last (n := 3) (α := fun _ : Fin 4 => ℝ) s y

theorem timeLine_smooth : ContDiff ℝ ∞ timeLine := by
  apply contDiff_piLp'
  intro i
  refine Fin.lastCases ?_ ?_ i
  · change ContDiff ℝ ∞ (fun u : ℝ => (Fin.snoc (fun _ : Fin 3 => (0 : ℝ)) u : Fin 4 → ℝ) 3)
    simp only [snoc_three]
    exact contDiff_id
  · intro j
    simpa [timeLine] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)))

theorem spatialSlice_smooth (s : ℝ) : ContDiff ℝ ∞ (spatialSlice s) := by
  apply contDiff_piLp'
  intro i
  refine Fin.lastCases ?_ ?_ i
  · change ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => (Fin.snoc y s : Fin 4 → ℝ) 3)
    simp only [snoc_three]
    exact contDiff_const
  · intro j
    simpa [spatialSlice] using
      (contDiff_apply ℝ ℝ j : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => y j))

/-- The witnesses in the literal target charge sequence are in fact smooth. -/
theorem chargeSequence_smooth (h : ℕ → 𝓢(Space,ℂ)) (hh : IsChargeSequence h) :
    ∃ (t : ℝ → ℝ) (b : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ ∞ t ∧ ContDiff ℝ ∞ b ∧
      HasCompactSupport t ∧ ∫ τ, t τ = 1 ∧ (∀ᶠ y in 𝓝 0, b y = 1) ∧
      HasCompactSupport b ∧
      ∀ R x, h R x = t (x 3) * b (fun i => x i.castSucc / (R+1)) := by
  obtain ⟨t,b,ht,hi,hb,hc,he⟩ := hh
  have hb0 : b 0 = 1 := hb.self_of_nhds
  have htn : ∃ s : ℝ, t s ≠ 0 := by
    by_contra! hz
    have ht0 : t = 0 := funext hz
    rw [ht0] at hi
    simp at hi
  obtain ⟨s,hs⟩ := htn
  have hT : t = fun u => Complex.reCLM ((h 0) (timeLine u)) := by
    funext u
    rw [he 0]
    have hlast : (3 : Fin 4) = Fin.last 3 := rfl
    simp [timeLine, hlast]
    change t u = t u * b 0
    rw [hb0, mul_one]
  have hB : b = fun y => (t s)⁻¹ * Complex.reCLM ((h 0) (spatialSlice s y)) := by
    funext y
    rw [he 0]
    simp [spatialSlice, snoc_three, hs]
  refine ⟨t,b,?_,?_,ht,hi,hb,hc,he⟩
  · rw [hT]
    exact Complex.reCLM.contDiff.comp ((h 0).smooth ⊤ |>.comp timeLine_smooth)
  · rw [hB]
    exact contDiff_const.mul
      (Complex.reCLM.contDiff.comp ((h 0).smooth ⊤ |>.comp (spatialSlice_smooth s)))

end
end Paper.TargetDonor
#print axioms Paper.TargetDonor.gamma_wick
#print axioms Paper.TargetDonor.gamma_pair_wick
#print axioms Paper.TargetDonor.gamma_triple_wick
#print axioms Paper.TargetDonor.chargeSequence_smooth
