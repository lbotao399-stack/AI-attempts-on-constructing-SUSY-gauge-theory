import SeaHopping.Expansion

/-! Integrate the signed contraction under the original link law. Divide by three colours and the original vacuum once. -/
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
variable (x : Site s.reference.geometry.n) (μ l : Fin 4)

def allHeights (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (μ l : Fin 4)
    (U : Field s) : ℂ :=
  ∑ c ∈ spectrumRows U, colourAtom s x μ l U c

def singlet (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (μ l : Fin 4) : ℂ :=
  ((∫ U, allHeights s x μ l U ∂links s) / s.Z) / 3

include hs in
theorem invariant_source (g : Frames s.reference.geometry.n) (U : Field s) :
    allHeights s x μ l (gauge g U) = allHeights s x μ l U := by
  rw [allHeights,allHeights,same_heights]
  exact Finset.sum_congr rfl fun c hc => invariant_atom hs x μ l g U hc

theorem all_rows :
    allHeights s x μ l = fun U => ∑ a : Fin 3,
      observed s (walkRow μ (x,l,a)) (pairedFamily s (readRow s (x,l,a))) (fun _ => 1) U := by
  funext U
  simp only [allHeights,colourAtom,observed,SeaSpectator.packet,SeaSpectator.support,one_mul]
  rw [Finset.sum_comm]

include hs in
theorem insertion_int (a : Fin 3) :
    Integrable (observed s (walkRow μ (x,l,a))
      (pairedFamily s (readRow s (x,l,a))) (fun _ => 1)) (links s) :=
  observed_integrable hs (walk_control _ _) (paired_control (read_control _))
    measurable_const (M:=1) (fun _ _ _ _ => (norm_one (α:=ℂ)).le)

include hs in
theorem source_int : Integrable (allHeights s x μ l) (links s) := by
  rw [all_rows]
  exact integrable_finset_sum _ (fun a _ => insertion_int hs x μ l a)

include hs in
theorem singlet_formula (a : Fin 3) :
    singlet s x μ l = coefficient (s:=s) x μ l *
      physical s (transport (.edge x μ) (otherSpin μ l) a) (readRow s (x,l,a)) := by
  have hz : (s.Z.re : ℂ) = s.Z := Complex.ext rfl (by rw [Complex.ofReal_im,stage_real])
  rw [singlet,all_rows,integral_finset_sum _ (fun k _ => insertion_int hs x μ l k),
    ← hz,Finset.sum_div]
  change (∑ k : Fin 3, value s (walkRow μ (x,l,k))
    (pairedFamily s (readRow s (x,l,k))) (fun _ => 1)) / 3 = _
  have e (k : Fin 3) : value s (walkRow μ (x,l,k))
      (pairedFamily s (readRow s (x,l,k))) (fun _ => 1) =
      physical s (walkRow μ (x,l,k)) (readRow s (x,l,k)) := by
    rw [value_const hs,one_mul]
    rfl
  simp_rw [e,link_identity hs]
  conv_rhs => rw [colour_coherent hs]
  rw [Fin.sum_univ_three]
  ring

#print axioms XuGap.SeaHopping.allHeights
#print axioms XuGap.SeaHopping.singlet
#print axioms XuGap.SeaHopping.invariant_source
#print axioms XuGap.SeaHopping.all_rows
#print axioms XuGap.SeaHopping.insertion_int
#print axioms XuGap.SeaHopping.source_int
#print axioms XuGap.SeaHopping.singlet_formula

end XuGap.SeaHopping
