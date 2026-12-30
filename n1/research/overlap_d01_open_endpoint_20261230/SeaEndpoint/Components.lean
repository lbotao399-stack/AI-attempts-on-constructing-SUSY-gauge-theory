import SeaEndpoint.Reverse

/-! The full sequence of three colour components is expanded inside each spectral projector before any integral. -/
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

theorem incoming_control : Controlled s (incoming p i b) 1 :=
  ⟨(in_cont p i b).measurable,fun U _ => (in_unit p i b U).le⟩

theorem component_pair (X : Op s.reference.geometry.n) (F : Row s.reference.geometry.n)
    (U : Field s) :
    pairing X F (incoming p i b U) =
      ∑ k : Fin 3, (entry p k b U : ℂ) * pairing X F (unitRow (x,i,k)) := by
  rw [expand,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [pairing,star_add,star_smul,Matrix.mulVec_add,Matrix.mulVec_smul,
    dotProduct_add,dotProduct_smul,smul_eq_mul,Complex.star_def,Complex.conj_ofReal]

include hs in
theorem charge_components (f : Family s) (U : Field s) (c : ℝ) :
    chargeAt s f (pairedFamily s (incoming p i b)) U c =
      ∑ k : Fin 3, (entry p k b U : ℂ) *
        chargeAt s f (pairedFamily s (readRow s (x,i,k))) U c := by
  simp only [charge_formula hs,pairedFamily,readRow,piece,← as_line]
  rw [component_pair,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

#print axioms XuGap.SeaEndpoint.incoming_control
#print axioms XuGap.SeaEndpoint.component_pair
#print axioms XuGap.SeaEndpoint.charge_components

end XuGap.SeaEndpoint
