import Regularity.Resolvent

/-!
# The isolated zero eigenvalue has the original continuum projector as its residue
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
open XuGap.NativePTransitions947 (Vec)
open XuGap.NativeGridCells947 (unitMeasure)
open Submodule
variable {s : Selection} {X Y U V : CellSpace} {u v : Vec → Fiber}


open scoped NNReal
variable {z : ℂ}

theorem kernel_shift (b : ‖z‖ < s.ε/96) (d : z ≠ 0)
    (h : distribution s X (z • X)) : X = 0 := by
  have u := Submodule.smul_mem _ z⁻¹ h.perp
  rw [inv_smul_smul₀ d] at u
  have t := h.bound
  rw [←complement_eq,complement_fixes u,norm_smul] at t
  by_contra m
  exact (not_lt_of_ge t) (mul_lt_mul_of_pos_right b (norm_pos_iff.mpr m))

theorem resolvent_iff (b : ‖z‖ < s.ε/96) (d : z ≠ 0) (X Y : CellSpace) :
    diracClosure s X (z • X - Y) ↔ X = resolventMap b Y := by
  rw [←maximal_minimal]
  constructor
  · intro h
    have t := h.sub (resolvent_right b d Y)
    rw [sub_sub_sub_cancel_right,←smul_sub] at t
    exact sub_eq_zero.mp (kernel_shift b d t)
  rintro rfl
  exact resolvent_right b d Y

theorem residue_rate (b : ‖z‖ < s.ε/96) (d : z ≠ 0) :
    ‖z • resolventMap b - limitingProjection s‖ ≤ ‖z‖/(s.ε/96-‖z‖) := by
  rw [resolventMap,smul_sub,smul_inv_smul₀ d,sub_right_comm,sub_self,zero_sub,norm_neg,
    norm_smul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (regular_norm b) (norm_nonneg _)

theorem residue_limit {ι : Type*} {l : Filter ι} {w : ι → ℂ}
    (a : Tendsto w l (𝓝 0)) (b : ∀ i, ‖w i‖ < s.ε/96) (d : ∀ᶠ i in l, w i ≠ 0) :
    Tendsto (fun i => w i • resolventMap (b i)) l (𝓝 (limitingProjection s)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have p : 0 < s.ε/96 := by have t := s.shift.1; positivity
  have y : Tendsto (fun i => ‖w i‖) l (𝓝 0) := by simpa only [norm_zero] using a.norm
  have t := y.div (y.const_sub (s.ε/96)) (by rw [sub_zero];exact p.ne')
  rw [zero_div] at t
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  exact d.mono fun i h => residue_rate (b i) h

#print axioms XuGap.MagneticGrid.Regularity.kernel_shift
#print axioms XuGap.MagneticGrid.Regularity.resolvent_iff
#print axioms XuGap.MagneticGrid.Regularity.residue_rate
#print axioms XuGap.MagneticGrid.Regularity.residue_limit

end XuGap.MagneticGrid.Regularity
