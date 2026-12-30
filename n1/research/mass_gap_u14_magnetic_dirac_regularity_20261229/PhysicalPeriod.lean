import Regularity.PhysicalVolume

/-!
# Periodizing a compact physical profile without changing its values on the cell
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

def periodize (d : ℝ) (f : Vec → ℝ) (y : Vec) :=
  ∑' k : Shift, physicalTest d f (shiftVec (-k) y)

theorem physical_smooth (d : ℝ) (p : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (physicalTest d f) :=
  p.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))

theorem periodic_lift (d : ℝ) (f : Vec → ℝ) : isPeriodic (periodize d f) := by
  intro x k
  change periodize d f (shiftVec k x) = _
  unfold periodize
  rw [←(Equiv.addLeft k).tsum_eq (fun i : Shift => physicalTest d f (shiftVec (-i) (shiftVec k x)))]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_addLeft,←shift_add,show -(k+i)+k = -i by abel]

theorem physical_near (v : 0 < d) (q : fits d f) (e : physicalTest d f a ≠ 0) :
    dist a originCell ≤ 1/4 := by
  have p := q.central_support v e
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  change -(1/4:ℝ) ≤ a i-1/2 ∧ a i-1/2 ≤ 1/4
  constructor <;> linarith [p i]

theorem same_on_box (v : 0 < d) (q : fits d f) (h : a ∈ box) :
    periodize d f a = physicalTest d f a := by
  unfold periodize
  rw [tsum_eq_single 0,neg_zero,shift_zero]
  intro k ne
  by_contra e
  apply ne
  funext i
  obtain ⟨x,y⟩ := q.central_support v e i
  simp only [shiftVec,Pi.neg_apply,Int.cast_neg] at x y
  have u : 0 ≤ a i := h.1 i
  have w : a i ≤ 1 := h.2 i
  exact no_crossing (k i) (by linarith) (by linarith)

theorem periodize_eq (v : 0 < d) (q : fits d f) {k : Shift}
    (h : dist (shiftVec (-k) a) originCell < 1/2) :
    periodize d f a = physicalTest d f (shiftVec (-k) a) := by
  apply tsum_eq_single k
  intro l ne
  by_contra e
  exact ne (nearby ((physical_near v q e).trans_lt (by norm_num)) h)

theorem periodize_smooth (v : 0 < d) (q : fits d f) (p : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (periodize d f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : ∃ k : Shift, dist (shiftVec (-k) x) originCell < 1/2
  · obtain ⟨k,h⟩ := h
    refine ((physical_smooth d p).comp (shifted (-k))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [((shifted (-k)).continuous.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds h)] with y g
    exact periodize_eq v q g
  · push_neg at h
    refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1/4)] with y hy
    have z (k : Shift) : physicalTest d f (shiftVec (-k) y) = 0 := by
      by_contra e
      have t := dist_triangle (shiftVec (-k) x) (shiftVec (-k) y) originCell
      rw [shift_dist,dist_comm x] at t
      linarith [Metric.mem_ball.mp hy,physical_near v q e,h k]
    simp [periodize,z]

#print axioms XuGap.MagneticGrid.Regularity.periodize
#print axioms XuGap.MagneticGrid.Regularity.physical_smooth
#print axioms XuGap.MagneticGrid.Regularity.periodic_lift
#print axioms XuGap.MagneticGrid.Regularity.physical_near
#print axioms XuGap.MagneticGrid.Regularity.same_on_box
#print axioms XuGap.MagneticGrid.Regularity.periodize_eq
#print axioms XuGap.MagneticGrid.Regularity.periodize_smooth

end XuGap.MagneticGrid.Regularity
