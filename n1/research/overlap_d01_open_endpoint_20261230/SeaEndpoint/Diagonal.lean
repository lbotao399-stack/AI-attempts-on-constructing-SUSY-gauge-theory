import SeaEndpoint.Resolve

/-! Conditional on the reported walk and height, the open word reduces to one signed coefficient times a diagonal height reading. -/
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
theorem reduce_to_diagonal (hne : x ≠ y)
    {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    value s (readRow s (x,i,a)) (pairedFamily s (incoming p i b))
        (φ ∘ jointReport (s:=s) p) =
      ∫ u, (channel a b u : ℂ) *
        value s (readRow s (x,i,a)) (pairedFamily s (readRow s (x,i,a))) (hold s φ u)
        ∂gaugeHaar := by
  rw [resolve hs p b i (read_control _) hφ bφ,Finset.sum_eq_single a]
  · rw [marked_haar hs p hne (read_control _) (read_control _) (row_fixed _ hne)
      (row_fixed _ hne) (weight_meas a b hφ) (weight_bound a b bφ)]
    simp_rw [held_scale]
  · exact fun k _ hk => distinct hs p a i hne hk (weight_meas k b hφ) (weight_bound k b bφ)
  · simp

include hs in
theorem alone (hne : x ≠ y) :
    best s (readRow s (x,i,a)) (pairedFamily s (incoming p i b))
        (MeasurableSpace.comap Prod.snd inferInstance) = 0 :=
  height_zero hs (read_control _) (incoming_control p b i) (pair_ne hne)
    (unit_root (x,i,a)) (in_root p i b)

include hs in
theorem unmarked (hne : x ≠ y) :
    physical s (readRow s (x,i,a)) (incoming p i b) = 0 :=
  ordered_zero hs (pair_ne hne) (unit_root (x,i,a)) (in_root p i b)

#print axioms XuGap.SeaEndpoint.reduce_to_diagonal
#print axioms XuGap.SeaEndpoint.alone
#print axioms XuGap.SeaEndpoint.unmarked

end XuGap.SeaEndpoint
