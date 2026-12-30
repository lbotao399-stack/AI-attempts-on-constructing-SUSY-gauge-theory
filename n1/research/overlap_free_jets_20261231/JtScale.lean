import JtCore

/-!
# Real amplitude scaling preserves the three free equations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open LatticeDag.Symmetry

def amp (Φ : Smooth) (s : ℝ) : Smooth where
  A μ x := s • Φ.A μ x
  A_smooth μ := contDiff_const.smul (Φ.A_smooth μ)
  size := Φ.size
  ψ k α x := (s : ℂ) • Φ.ψ k α x
  ψ_smooth k α := contDiff_const.smul (Φ.ψ_smooth k α)

theorem amp_free (Φ : Smooth) (s : ℝ) (h : Φ.Free) : (amp Φ s).Free := by
  constructor
  · intro x a
    change ∑ μ, x μ * (s * Φ.A μ x a) = 0
    simp_rw [mul_left_comm (x _) s]
    rw [← Finset.mul_sum, h.radial, mul_zero]
  · intro ν x
    have pd (μ ρ : Fin 4) : partialD μ ((amp Φ s).A ρ) = fun y => s • partialD μ (Φ.A ρ) y := by
      funext y
      exact congrArg (fun f : R4 →L[ℝ] (Fin 3 → ℝ) => f (Pi.single μ 1))
        (fderiv_const_smul ((Φ.A_smooth ρ).differentiable (by simp) y) s)
    have cd (μ ρ : Fin 4) : ContDiff ℝ ∞ (partialD μ (Φ.A ρ)) :=
      ((Φ.A_smooth ρ).fderiv_right (by simp)).clm_apply contDiff_const
    have step (μ : Fin 4) : partialD μ (fun y => partialD μ ((amp Φ s).A ν) y -
        partialD ν ((amp Φ s).A μ) y) x =
        s • partialD μ (fun y => partialD μ (Φ.A ν) y - partialD ν (Φ.A μ) y) x := by
      simp only [pd,← smul_sub]
      exact congrArg (fun f : R4 →L[ℝ] (Fin 3 → ℝ) => f (Pi.single μ 1))
        (fderiv_const_smul (((cd μ ν).sub (cd ν μ)).differentiable (by simp) x) s)
    simp only [step,← Finset.smul_sum,h.maxwell,smul_zero]
  · intro k α x
    change (∑ μ, ∑ β, XuGap.ActualFiniteSU2OverlapU01.gammaSpin μ α β •
      partialD μ (fun y => (s : ℂ) • Φ.ψ k β y) x) = 0
    simp only [partialD_smul _ (Φ.ψ_smooth k _)]
    simp_rw [smul_comm (XuGap.ActualFiniteSU2OverlapU01.gammaSpin _ _ _) (s : ℂ)]
    rw [show (∑ μ, ∑ β, (s : ℂ) • XuGap.ActualFiniteSU2OverlapU01.gammaSpin μ α β •
        partialD μ (Φ.ψ k β) x) = (s : ℂ) • 0 by
          rw [← h.dirac k α x];simp only [Finset.smul_sum]]
    exact smul_zero _

theorem amp_pot (Φ : Smooth) (s : ℝ) (μ : Fin 4) :
    (amp Φ s).pot μ = fun x => (s : ℂ) • Φ.pot μ x := by
  ext x a
  simp only [Smooth.pot,amp, Pi.smul_apply, smul_eq_mul,Complex.ofReal_mul]

#print axioms LinearJets.amp
#print axioms LinearJets.amp_free
#print axioms LinearJets.amp_pot
end LinearJets
