import LocalBounds.LinePoly
import LocalBounds.WordBounds

/-!
Uniform localization in the regularization index for each pair of
fixed separated sites. Only the reading along the time direction
is smeared, and the estimates are on a strictly open diamond.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}


theorem Compose.site_inside (x : Spacetime) {R : ℝ} (hx : |x 0| + ‖space x‖ ≤ R)
    (j : ℕ) (u : ℝ) (hu : siteTest j u ≠ 0) :
    x + u • basis 0 ∈ diamond 0 (R+1) := by
  have hs := timeBump_support innerTime j (show u ∈ Function.support ⇑(siteTest j) from hu)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
  have hi : |u| ≤ 1/16 :=
    hs.trans (div_le_self innerTime.rOut_pos.le (one_le_pow₀ (by norm_num)))
  have hz : space (basis 0) = 0 := by
    ext i
    change (basis 0) i.succ = 0
    simp [basis]
  have h0 : (u • basis 0) 0 = u := by simp [basis]
  change |(x + u • basis 0) 0 - (0:Spacetime) 0| + ‖space (x + u • basis 0) - space 0‖ < R+1
  rw [Pi.add_apply,h0,Pi.zero_apply,sub_zero,map_add,map_smul,hz,smul_zero,add_zero,map_zero,sub_zero]
  linarith [abs_add_le (x 0) u]

theorem Compose.ordered_local (F : PointFamily m Λ) (a b : Λ) (w : Momentum) (r : ℝ) :
    ∃ R : ℝ, ∀ i, LinePoly F g pos (diamond 0 R) (xor (F.parity a) (F.parity b))
      (orderedWord g pos F a b w r i) := by
  let size (x : Spacetime) := |x 0| + ‖space x‖
  let x := sitePosition w r false
  let y := sitePosition w r true
  exact ⟨max (size x) (size y) + 1,fun i => .prod
    (.read a x _ (site_inside x (le_max_left _ _) i))
    (.read b y _ (site_inside y (le_max_right _ _) i))⟩

#print axioms XuGap.Compose.site_inside
#print axioms XuGap.Compose.ordered_local
end XuGap
