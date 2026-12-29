import XuGap.WardFiber
import XuGap.WardMatrices
import XuGap.ActualU1GaugeContinuityU01
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differentiability through the support boundary of the smooth Haar collar
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
namespace XuGap.Measured

variable {Ω : Type} [TopologicalSpace Ω] {T : LinkFlow Ω} {x : Ω} {u : Ω → Mat2}

theorem glue_bump (A : Mat2) :
    cutoffBump A = expNegInvGlue (1-(240:ℝ)^2*(2-traceReal A)) := by
  unfold cutoffBump expNegInvGlue
  split_ifs with h₁ h₂ h₂ <;> first | rfl | linarith

theorem Along.bump (h : Along T u x) : Along T (fun y => cutoffBump (u y)) x := by
  simp only [glue_bump]
  have b := (along_const (1:ℝ)).sub
    ((along_const ((240:ℝ)^2)).times ((along_const (2:ℝ)).sub h.trace))
  exact b.comp (expNegInvGlue.contDiff (n := 1)).contDiffAt

variable [CompactSpace Ω] [T2Space Ω] [FirstCountableTopology Ω]

theorem along_collar (h : ∀ y, Along T u y) (z : Ω) :
    Along T (fun y => collar (u y)) z := by
  apply along_fiber gaugeHaar (f := fun p =>
    cutoffBump (fundamental p.2) * cutoffBump (star (u p.1) * fundamental p.2))
  intro p
  have k : Along (T.extend SU2) (fun q => fundamental q.2) p :=
    along_second fundamental_continuous _
  have l : Along (T.extend SU2) (fun q => u q.1) p := (h p.1).first
  exact k.bump.times (l.adjoint.times k).bump

theorem along_weight (β : ℝ) (h : ∀ y, Along T u y) (z : Ω) :
    Along T (fun y => plaquetteWeight β (u y)) z :=
  (((along_const (β/2)).times (h z).trace).comp
    Real.contDiff_exp.contDiffAt).times (along_collar h z)

#print axioms XuGap.Measured.glue_bump
#print axioms XuGap.Measured.Along.bump
#print axioms XuGap.Measured.along_collar
#print axioms XuGap.Measured.along_weight

end XuGap.Measured
