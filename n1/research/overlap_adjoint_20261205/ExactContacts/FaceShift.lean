import ExactContacts.FaceDeficit

/-!
# Exact coupling shift for both unmodified collars
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

open XuGap.ActualU1GaugeContinuityU01
attribute [local instance] linkProb

theorem bare_nonneg (P : Bool) (β : ℝ) (U : Config n) : 0 ≤ bare P β U := by
  unfold bare
  split
  · exact Recon.Flux.density_nonneg _ _
  exact density_nonneg _ _

theorem bare_continuous (P : Bool) (β : ℝ) : Continuous (bare (n:=n) P β) := by
  cases P
  · exact gaugeDensity_continuous _
  exact LatticeDag.Periodic.gaugeDensity_continuous _

theorem bare_int (P : Bool) (β : ℝ) : Integrable (bare P β) (linkMeasure n) :=
  (bare_continuous P β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bare_factored (P : Bool) (β : ℝ) (U : Config n) :
    bare P β U = Real.exp (β * Recon.Partition.action (face P U)) * bare P 0 U := by
  have f (b : ℝ) :
      (bare P b U : ℂ) = ∏ x, ∏ μ, ∏ ν, if μ < ν then
        LatticeDag.Energy.weightC b (face P U x μ ν) else 1 := by
    simp only [LatticeDag.Energy.weight_real]
    cases P <;> simp [bare,face,gaugeDensity,Magnetic.gaugeDensity,apply_ite (Complex.ofReal)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,f β,f 0,
    Recon.Partition.prod_weight,Recon.Partition.prod_weight]
  simp

theorem bare_shift (P : Bool) (β t : ℝ) (U : Config n) :
    Real.exp (t * deficit P U) * bare P β U =
      Real.exp t ^ (6*n^4) * bare P (β-t) U := by
  rw [bare_factored P β,bare_factored P (β-t),←mul_assoc,←mul_assoc,
    ←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,deficit]
  push_cast
  ring_nf

theorem tilt (P : Bool) (n : ℕ) [NeZero n] (β t : ℝ) :
    (∫ U, Real.exp (t * deficit P U) * bare P β U ∂linkMeasure n) =
      Real.exp t^(6*n^4) * ∫ U, bare P (β-t) U ∂linkMeasure n := by
  simp only [bare_shift,integral_const_mul]

end ExactContacts.Curvature
