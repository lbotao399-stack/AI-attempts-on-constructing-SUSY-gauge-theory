import Recovered.Radius

/-! Short paths of pairs lie strictly off every periodic contact at each sufficiently fine test mesh. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}

open XuGap.MagneticFock947
open scoped ContDiff
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {u : ℝ}


def clearPath (m : ℕ) (x y : MagCoord × MagCoord) :=
  ∀ r ∈ Set.Icc (0:ℝ) 1, tsupport (slide m x.1 y.1 r) ×ˢ
    tsupport (slide m x.2 y.2 r) ⊆ offPeriods

theorem clear_slots (h : clearPath m x y) (a : u ∈ Set.Icc (0:ℝ) 1) :
    tsupport (velocity m x.1 y.1 u) ×ˢ tsupport (slide m x.2 y.2 u) ⊆ offPeriods ∧
    tsupport (slide m x.1 y.1 u) ×ˢ tsupport (velocity m x.2 y.2 u) ⊆ offPeriods :=
  ⟨fun _ b => h _ a ⟨derivative_inside _ _ _ _ b.1,b.2⟩,
    fun _ b => h _ a ⟨b.1,derivative_inside _ _ _ _ b.2⟩⟩

theorem travel_bound {r : ℝ} (p : r ∈ Set.Icc (0:ℝ) 1) (x y : MagCoord × MagCoord) :
    dist (travel x.1 y.1 r,travel x.2 y.2 r) x ≤ dist y x := by
  change dist (x + r • (y-x)) x ≤ _
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1,dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) p.2

theorem cleared (e : x ∈ offPeriods) :
    ∃ U ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ y ∈ U, clearPath m x y := by
  obtain ⟨δ,a,b⟩ := Metric.isOpen_iff.mp period_open x e
  refine ⟨Metric.ball x (δ/2),Metric.ball_mem_nhds _ (half_pos a),?_⟩
  filter_upwards [mesh_resolution.eventually (gt_mem_nhds
    (show 0 < δ/4 by positivity))] with m t
  intro y u r p
  rintro ⟨w,z⟩ ⟨v,h⟩
  obtain ⟨i,g⟩ := mesh_near m v
  obtain ⟨j,q⟩ := mesh_near m h
  apply distinct_lift i j
  apply b
  rw [Metric.mem_ball]
  apply lt_of_le_of_lt (dist_triangle _ (travel x.1 y.1 r,travel x.2 y.2 r) _)
  rw [Prod.dist_eq]
  have s := (travel_bound p x y).trans_lt (Metric.mem_ball.mp u)
  change ((m+3:ℕ):ℝ)⁻¹ < δ/4 at t
  linarith only [max_le g q,s,t]

#print axioms XuGap.MagneticGrid.Recovered.clearPath
#print axioms XuGap.MagneticGrid.Recovered.clear_slots
#print axioms XuGap.MagneticGrid.Recovered.travel_bound
#print axioms XuGap.MagneticGrid.Recovered.cleared

end XuGap.MagneticGrid.Recovered
end
