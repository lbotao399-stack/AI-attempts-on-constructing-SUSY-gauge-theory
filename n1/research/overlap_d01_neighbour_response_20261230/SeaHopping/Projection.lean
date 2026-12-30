import SeaHopping.Slicing

/-! A simultaneous Haar change at y leaves the matched path row fixed in its frame. A separate colour change at x eliminates the other two components. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (i l : Fin 4) (a b : Fin 3)

include hs in
theorem off_colour (hne : x ≠ y) {k : Fin 3} (hk : k ≠ a)
    {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    value s (transport p i k) (pairedFamily s (readRow s (x,l,a)))
      (φ ∘ jointReport p) = 0 := by
  rw [marked_haar hs p hne (transport_control p i k) (read_control _) (transport_fixed p i k hne)
      (row_fixed _ hne) hφ bφ]
  obtain ⟨t,hi,hj⟩ := separate (show (x,k) ≠ (x,a) by simp [hk])
  have e (u : SU2) : value s (transport p i k) (pairedFamily s (readRow s (x,l,a)))
      (hold s φ u) = 0 :=
    fixed_zero hs (transport_root p i k) (unit_root (x,l,a)) hi hj (funext fun _ => rfl)
  simp_rw [e]
  exact integral_zero _ _

include hs in
theorem raw_reduction (hne : x ≠ y)
    {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    value s (readRow s (y,i,b)) (pairedFamily s (readRow s (x,l,a))) (φ ∘ jointReport p) =
      ∫ u, (channel a b u : ℂ) *
        value s (transport p i a) (pairedFamily s (readRow s (x,l,a))) (hold s φ u)
        ∂gaugeHaar := by
  rw [raw_value hs p i b (read_control _) hφ bφ,Finset.sum_eq_single a]
  · rw [marked_haar hs p hne (transport_control p i a) (read_control _) (transport_fixed p i a hne)
      (row_fixed _ hne) (weight_meas a b hφ) (weight_bound a b bφ)]
    simp_rw [held_scale]
  · exact fun k _ hk => off_colour hs p i l a hne hk (weight_meas k b hφ) (weight_bound k b bφ)
  · simp

#print axioms XuGap.SeaHopping.off_colour
#print axioms XuGap.SeaHopping.raw_reduction

end XuGap.SeaHopping
