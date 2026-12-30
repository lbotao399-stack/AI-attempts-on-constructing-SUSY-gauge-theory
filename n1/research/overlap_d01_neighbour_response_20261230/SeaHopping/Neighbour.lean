import SeaHopping.Colour

/-! A deterministic neighbour, common to every starting colour, has a signal independent of the positive sea mass scale. The phase includes the actual seam. -/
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

def coefficient (x : Site s.reference.geometry.n) (μ l : Fin 4) : ℂ :=
  phase μ l * boundary (.edge x μ)

theorem coefficient_unit (μ : Fin 4) : ‖coefficient (s:=s) x μ l‖ = 1 := by
  rw [coefficient,norm_mul,phase_unit,boundary_unit,one_mul]

include hs in
theorem link_identity (μ : Fin 4) :
    physical s (walkRow μ (x,l,a)) (readRow s (x,l,a)) =
      coefficient (s:=s) x μ l *
        physical s (transport (.edge x μ) (otherSpin μ l) 0) (readRow s (x,l,0)) := by
  change physical s (phase μ l • SeaRoots.segment (.edge x μ) (otherSpin μ l) a) _ = _
  rw [← seam_action,← mul_smul,phase_action hs,colour_coherent hs]
  rfl

include hs in
theorem good_link :
    ∃ (x : Site s.reference.geometry.n) (μ l : Fin 4),
      ∀ a : Fin 3, rate s.reference.geometry.n / 8 ≤
        ‖physical s (transport (.edge x μ) (otherSpin μ l) a) (readRow s (x,l,a))‖ := by
  obtain ⟨μ,⟨z,t,k⟩,h⟩ := direction_exists hs
  refine ⟨z,μ,t,fun c => ?_⟩
  unfold response at h
  rw [link_identity hs] at h
  rw [colour_coherent hs]
  refine h.trans ?_
  generalize physical s (transport (.edge z μ) (otherSpin μ t) 0) (readRow s (z,t,0)) = v
  have e := (neg_le_abs (coefficient (s:=s) z μ t * v).re).trans
    (Complex.abs_re_le_norm (coefficient (s:=s) z μ t * v))
  rwa [norm_mul,coefficient_unit,one_mul] at e

#print axioms XuGap.SeaHopping.coefficient
#print axioms XuGap.SeaHopping.coefficient_unit
#print axioms XuGap.SeaHopping.link_identity
#print axioms XuGap.SeaHopping.good_link

end XuGap.SeaHopping
