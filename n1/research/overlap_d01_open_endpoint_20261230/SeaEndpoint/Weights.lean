import SeaEndpoint.Components

/-! A bounded Borel test stays in the unit disk after multiplication by any adjoint coefficient. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)
variable (i : Fin 4)

def weight (φ : Test) : Test := fun z => (channel a b z.1 : ℂ) * φ z

theorem weight_meas {φ : Test} (hφ : Measurable φ) : Measurable (weight a b φ) :=
  ((Complex.continuous_ofReal.comp ((channel_cont a b).comp continuous_fst)).measurable).mul hφ

theorem weight_bound {φ : Test} (hφ : ∀ z, ‖φ z‖ ≤ 1) (z : SU2 × ℝ) :
    ‖weight a b φ z‖ ≤ 1 := by
  rw [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_one₀ (channel_bound _ _ _) (norm_nonneg _) (hφ _)

include hs in
theorem observed_components (f : Family s) (φ : Test) (U : Field s) :
    observed s f (pairedFamily s (incoming p i b)) (φ ∘ jointReport (s:=s) p) U =
      ∑ k : Fin 3, observed s f (pairedFamily s (readRow s (x,i,k)))
        (weight k b φ ∘ jointReport (s:=s) p) U := by
  simp only [observed,SeaSpectator.packet,charge_components hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply,weight,jointReport,channel,entry,← mul_assoc]
  rw [mul_comm (φ _)]

#print axioms XuGap.SeaEndpoint.weight
#print axioms XuGap.SeaEndpoint.weight_meas
#print axioms XuGap.SeaEndpoint.weight_bound
#print axioms XuGap.SeaEndpoint.observed_components

end XuGap.SeaEndpoint
