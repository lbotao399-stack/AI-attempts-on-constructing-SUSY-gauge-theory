import SeaEndpoint.Weights

/-! Integrate each component against the same original denominator. Distinct colours at the initial vertex cancel after averaging the endpoint. -/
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

include hs in
theorem resolve (hf : Controlled s f A) {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    value s f (pairedFamily s (incoming p i b)) (φ ∘ jointReport (s:=s) p) =
      ∑ k : Fin 3, value s f (pairedFamily s (readRow s (x,i,k)))
        (weight k b φ ∘ jointReport (s:=s) p) := by
  unfold value
  simp_rw [observed_components hs]
  rw [integral_finset_sum,Finset.sum_div]
  intro k _
  exact observed_integrable hs hf (paired_control (read_control _))
    ((weight_meas k b hφ).comp (joint_meas p)) (M:=1)
    (fun _ _ _ _ => weight_bound k b bφ _)

include hs in
theorem distinct (hne : x ≠ y) {k : Fin 3} (hk : k ≠ a)
    {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    value s (readRow s (x,i,a)) (pairedFamily s (readRow s (x,i,k)))
        (φ ∘ jointReport (s:=s) p) = 0 := by
  rw [marked_haar hs p hne (read_control _) (read_control _) (row_fixed _ hne)
      (row_fixed _ hne) hφ bφ]
  obtain ⟨t,hi,hj⟩ := separate (show (x,a) ≠ (x,k) by simp [Ne.symm hk])
  have e (u : SU2) : value s (readRow s (x,i,a)) (pairedFamily s (readRow s (x,i,k)))
      (hold s φ u) = 0 :=
    fixed_zero hs (unit_root (x,i,a)) (unit_root (x,i,k)) hi hj (funext fun _ => rfl)
  simp_rw [e]
  exact integral_zero _ _

theorem held_scale (s : ActualU1ResidualStage) (f w : Family s) (φ : Test) (u : SU2) :
    value s f w (hold s (weight a b φ) u) =
      (channel a b u : ℂ) * value s f w (hold s φ u) := by
  unfold value observed SeaSpectator.packet hold weight
  simp only [mul_assoc,← Finset.mul_sum,integral_const_mul,mul_div_assoc]

#print axioms XuGap.SeaEndpoint.resolve
#print axioms XuGap.SeaEndpoint.distinct
#print axioms XuGap.SeaEndpoint.held_scale

end XuGap.SeaEndpoint
