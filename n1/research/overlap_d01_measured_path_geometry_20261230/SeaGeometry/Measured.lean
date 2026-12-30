import SeaGeometry.Price
import SeaGeometry.Counting

/-! The two estimates of Paths (1) together and their consequence for whole-height variation. The signed price has no spectator in its integral. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {ι κ : Type*} {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {T : Roster s.reference.geometry.n ι κ}
    {r B : ℕ} {P W d : ℝ}

include hs in
theorem paths {L : ℕ} (h : Plan T B W s.reference.spacing) (hl : overlap T L)
    (hP : 0 ≤ P) (hr : 4 ≤ r) (hp : ListBounds s T r P)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d) :
    (∀ U, ‖col (assembled T U)‖ ≤ Real.sqrt (L*W*s.reference.spacing)) ∧
    budget s (assembled T) ≤ W * envelope B r P d s.reference.spacing :=
  ⟨pointwise T h hl,price hs h hP hr hp h₁ hd⟩

include hs in
theorem variation_sq (h : Plan T B W s.reference.spacing)
    (hP : 0 ≤ P) (hr : 4 ≤ r) (hp : ListBounds s T r P)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    {g : Family s} (hg : Continuous g) :
    s.mass * readTV s (assembled T) g ^ 2 ≤
      (W * envelope B r P d s.reference.spacing) * second s g := by
  have hz : 0 ≤ second s g := by
    apply div_nonneg _ (stage_positive s hs).le
    exact integral_nonneg fun U => mul_nonneg (sea_nonneg s hs U) (sq_nonneg _)
  rw [read_eq hs]
  exact (total_sq hs (assembled_cont T) hg).trans
    (mul_le_mul_of_nonneg_right (price hs h hP hr hp h₁ hd) hz)

include hs in
theorem variation_bound (h : Plan T B W s.reference.spacing)
    (hP : 0 ≤ P) (hr : 4 ≤ r) (hp : ListBounds s T r P)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    {g : Family s} (hg : Continuous g) {H : ℝ} (hH : 0 ≤ H)
    (hG : ∀ U, Active s.reference.beta U s.mass → ‖col (g U)‖ ≤ H) :
    readTV s (assembled T) g ≤
      H * Real.sqrt (W * envelope B r P d s.reference.spacing / s.mass) := by
  rw [read_eq hs]
  exact (total_bound hs (assembled_cont T) hg hH hG).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (price hs h hP hr hp h₁ hd) (residual_mass_pos s hs).le)) hH)

#print axioms XuGap.SeaGeometry.paths
#print axioms XuGap.SeaGeometry.variation_sq
#print axioms XuGap.SeaGeometry.variation_bound

end XuGap.SeaGeometry
