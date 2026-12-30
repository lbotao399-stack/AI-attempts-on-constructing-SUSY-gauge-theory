import SeaFilter.Diagonals

/-! All axes have one common value for each bounded Borel height test. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def ft (s : ActualU1ResidualStage) (i : Fin 4) (v : ℝ → ℂ) (U : Field s) : ℂ :=
  (sea s U : ℂ) * Matrix.trace (insert U i v * center U s.mass)

def common (s : ActualU1ResidualStage) (v : ℝ → ℂ) := fixedSlot s 0 v

theorem sum_rows (i : Fin 4) (v : ℝ → ℂ) (U : Field s) :
    ft s i v U = ∑ j, rowMass s i j v U := by
  simp only [ft,Matrix.trace,Matrix.diag_apply,Finset.mul_sum,rowMass]

variable {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1)
include hs hv bv

theorem ft_ok (i : Fin 4) : Integrable (ft s i v) (links s) := by
  rw [funext (sum_rows (s:=s) i v)]
  exact integrable_finset_sum _ (fun j _ => row_measure hs i j hv bv)

theorem trace_slot (i : Fin 4) :
    traceRead s (fun U => insert U i v) =
      (Fintype.card (Slot s.reference.geometry.n) : ℂ) * fixedSlot s i v := by
  change ((∫ U, ft s i v U ∂links s) / s.Z) = _
  simp_rw [sum_rows]
  rw [integral_finset_sum Finset.univ (fun j _ => row_measure hs i j hv bv),Finset.sum_div]
  change ∑ j, diagRead s (fun U => insert U i v) j = _
  simp only [each_slot hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem each_fixed (i : Fin 4) : fixedSlot s i v = common s v := by
  by_cases h : i = 0
  · rw [h,common]
  have t := trace_exchange hs (exchangeAxes h) (fun U => insert U (Equiv.swap i 0 i) v)
    (fun U => insert U i v) (fun U => insert_move (exchangeAxes h) (swap_forward h U i) v)
  rw [Equiv.swap_apply_left,trace_slot hs hv bv,trace_slot hs hv bv] at t
  have z : (Fintype.card (Slot s.reference.geometry.n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact mul_left_cancel₀ z t

theorem common_hit (x : Site s.reference.geometry.n) (i l : Fin 4) (a : Fin 3) :
    -(coefficient (s:=s) x i l * hit s x i l a v) = common s v := by
  rw [← hit_read hs,each_slot hs,each_fixed hs hv bv]

#print axioms XuGap.SeaFilter.ft
#print axioms XuGap.SeaFilter.common
#print axioms XuGap.SeaFilter.sum_rows
#print axioms XuGap.SeaFilter.ft_ok
#print axioms XuGap.SeaFilter.trace_slot
#print axioms XuGap.SeaFilter.each_fixed
#print axioms XuGap.SeaFilter.common_hit

end XuGap.SeaFilter
