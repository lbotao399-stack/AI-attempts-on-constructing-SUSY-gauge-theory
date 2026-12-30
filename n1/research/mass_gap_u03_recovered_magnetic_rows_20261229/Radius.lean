import Recovered.Infinitesimal

/-! A moving derivative cannot add contact support. -/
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


theorem velocity_formula (m : ℕ) (x y : MagCoord) (r : ℝ) (w : MagCoord) :
    velocity m x y r w = fderiv ℝ (slide m x y r) w (x-y) := by
  have d := (mesh_regular (by omega : 2 < m+3) 0).differentiable (by simp)
  have b := (hasFDerivAt_id (𝕜:=ℝ) w).sub_const (travel x y r)
  have c := (d _).hasFDerivAt.comp w b
  have h : slide m x y r = (meshCell (m+3) 0) ∘
      (fun t : MagCoord => id t - travel x y r) := funext (translated m x y r)
  rw [h,c.fderiv]
  rfl

theorem derivative_inside (m : ℕ) (x y : MagCoord) (r : ℝ) :
    tsupport (velocity m x y r) ⊆ tsupport (slide m x y r) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro w a
  by_contra e
  exact a (by rw [velocity_formula,fderiv_of_not_mem_tsupport ℝ e]; rfl)

theorem mesh_near (m : ℕ) {x y : MagCoord}
    (u : y ∈ tsupport (meshCell (m+3) x)) :
    ∃ j, dist (shiftedPoint y j) x ≤ 2 * (((m+3:ℕ):ℝ)⁻¹) := by
  obtain ⟨w,h,q⟩ := Metric.mem_closure_iff.mp u (((m+3:ℕ):ℝ)⁻¹) (by positivity)
  obtain ⟨j,b⟩ := mesh_short (by omega : 2 < m+3) h
  have r := lift_near b (by positivity)
  refine ⟨-j,?_⟩
  have a : dist (shiftedPoint y (-j)) (shiftedPoint w (-j)) = dist y w :=
    dist_add_right y w (fun i => ((-j) i:ℝ))
  rw [two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (a.trans_le q.le) r)

#print axioms XuGap.MagneticGrid.Recovered.velocity_formula
#print axioms XuGap.MagneticGrid.Recovered.derivative_inside
#print axioms XuGap.MagneticGrid.Recovered.mesh_near

end XuGap.MagneticGrid.Recovered
end
