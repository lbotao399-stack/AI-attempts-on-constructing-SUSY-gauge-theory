import XuGap.WardLinkRotation
import XuGap.WardCollar
import XuGap.HaarSupport
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Derivative of the literal gauge density and its behavior at zeros
-/

noncomputable section
open Filter
open scoped Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] (R : LinkRotation n) (β : ℝ) (U : Config n)

theorem along_density : Along R.flow (gaugeDensity β) U := by
  let w (x : Site n) (μ ν : Fin 4) (V : Config n) :=
    if μ < ν then plaquetteWeight β (plaquette V x μ ν) else 1
  have hw (x : Site n) (μ ν : Fin 4) : Along R.flow (w x μ ν) U := by
    by_cases ha : μ < ν
    · simp only [w,if_pos ha]
      exact along_weight β (fun V => along_plaquette R V x μ ν) U
    · simp only [w,if_neg ha]
      exact along_const _
  apply along_prod Finset.univ (fun x V => ∏ μ, ∏ ν, w x μ ν V)
  intro x
  apply along_prod Finset.univ (fun μ V => ∏ ν, w x μ ν V)
  intro μ
  exact along_prod Finset.univ (w x μ) (hw x μ)

def gaugeFactor (β : ℝ) (U : Config n) : ℂ := ↑(gaugeDensity β U)

theorem along_factor : Along R.flow (gaugeFactor β) U := (along_density R β U).toComplex

theorem factor_zero (hz : gaugeDensity β U = 0) :
    velocity R.flow (gaugeFactor β) U = 0 := by
  have hm : IsLocalMin (fun t => gaugeDensity β (R.flow.move t U)) 0 := by
    apply Eventually.of_forall
    intro t
    change gaugeDensity β (R.flow.move 0 U) ≤ gaugeDensity β (R.flow.move t U)
    rw [R.flow.zero,hz]
    exact density_nonneg β _
  have hd := (along_density R β U).at_zero
  have he := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd)
  rw [hm.hasDerivAt_eq_zero hd,map_zero] at he
  exact he.deriv

theorem density_live (h : gaugeDensity β U ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), gaugeDensity β (R.flow.move t U) ≠ 0 := by
  have ht : Tendsto (fun t => R.flow.move t U) (𝓝 0) (𝓝 U) := by
    simpa only [ContinuousAt,R.flow.zero] using (R.flow.path U).continuousAt (x := 0)
  exact ht.eventually ((along_density R β U).1.eventually_ne h)

#print axioms XuGap.Measured.along_density
#print axioms XuGap.Measured.gaugeFactor
#print axioms XuGap.Measured.along_factor
#print axioms XuGap.Measured.factor_zero
#print axioms XuGap.Measured.density_live

end XuGap.Measured
