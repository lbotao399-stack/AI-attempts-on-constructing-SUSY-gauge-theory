import SeaEndpoint.Half

/-! The two rows and the real coefficient are bounded continuous functions on the original finite link space. Only the stronger sign test uses a cut. -/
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

def probe (P : Field s × ℝ) : ℂ := (entry p a b P.1 : ℂ)

theorem probe_cont : Continuous (probe (s:=s) p a b) :=
  Complex.continuous_ofReal.comp ((channel_cont a b).comp ((read_cont p).comp continuous_fst))

theorem probe_unit (P : Field s × ℝ) : ‖probe p a b P‖ ≤ 1 := by
  rw [probe,Complex.norm_real,Real.norm_eq_abs]
  exact channel_bound _ _ _

theorem pair_cont : Continuous (pairedFamily s (incoming p i b)) := by
  have h : Continuous (fun g : Row s.reference.geometry.n => partnerRow g) := by
    simp only [partnerRow,Matrix.mulVec,dotProduct]
    fun_prop
  exact h.comp (in_cont p i b)

theorem pair_unit (U : Field s) : ‖col (pairedFamily s (incoming p i b) U)‖ = 1 := by
  rw [pairedFamily,← mate_norm,mate_conjugate,dual_norm,in_unit]

include hs in
theorem probe_price (hne : x ≠ y) :
    ‖value s (readRow s (x,i,a)) (pairedFamily s (incoming p i b)) (probe p a b)‖ =
      budget s (readRow s (x,i,a)) / 3 := by
  have hn := (tv_pos hs _ _).trans_eq (partner_tv hs (read_chiral (x,i,a)))
  rw [show probe (s:=s) p a b = fun P => (entry p a b P.1 : ℂ) from rfl,
    polynomial_read hs p a b i hne,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hn]
  norm_num

#print axioms XuGap.SeaEndpoint.probe
#print axioms XuGap.SeaEndpoint.probe_cont
#print axioms XuGap.SeaEndpoint.probe_unit
#print axioms XuGap.SeaEndpoint.pair_cont
#print axioms XuGap.SeaEndpoint.pair_unit
#print axioms XuGap.SeaEndpoint.probe_price

end XuGap.SeaEndpoint
