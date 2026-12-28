import MarkedScale

/-!
# One choice of terminal side before the period and cutoff limits
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {K : ℕ} {U : Config S.n} {B D : ℝ} {s : Selection}
variable {d : Band U B} {m : ℕ} {Z : Reading d m}
variable {L : List Stencil} {z : Increments S.n} {b e : ℝ}
variable {x W R J r C a : ℝ} {p : PatchChoice}

def Fits (D B : ℝ) (s : Selection) (J R x e : ℝ) (n : ℕ) : Prop :=
  0 ≤ e ∧ e ≤ 1/2 ∧ remainderCap D B J s*e ≤ 1/128 ∧
  ∀ L, shortList L x R → stencilMass L ≤ J →
    stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ 1/2304

theorem eventual_fit (D B J R : ℝ) (s : Selection) (p : 0 ≤ D) (a : 0 ≤ B)
    (v : 0 ≤ R) {ε : ℝ → ℝ} (pe : ∀ᶠ x in atTop, 0 ≤ ε x)
    (he : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, targetSide x ≤ n → Fits D B s J R x (ε x) n := by
  have t : Tendsto (fun x => remainderCap D B J s * ε x) atTop (𝓝 0) := by
    simpa using he.const_mul (remainderCap D B J s)
  filter_upwards [pe,he.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/128)),
    short_enough R J D B p a v] with x u h g w
  exact fun n hn => ⟨u,h,g,w n hn⟩

theorem fits_budget (d : Band U B) (a : d.A = projectionPrice)
    (v : Fits D B s J R S.x e S.n) (l : shortList L S.x R) (j : stencilMass L ≤ J) :
    e ≤ 1/2 ∧ stencilPrice L*shiftPrice D B*(S.n:ℝ)⁻¹ ≤ 1 ∧
      fullBudget d D s L e ≤ 1/64 := by
  obtain ⟨p,q,c,t⟩ := v
  have r := t L l j
  have m := (mul_le_mul_of_nonneg_right (remainder_cap d D s a j) p).trans c
  refine ⟨q,r.trans (by norm_num),?_⟩
  rw [fullBudget]
  linarith only [r,m]

theorem total_price_pos (D W : ℝ) (d : 0 ≤ D) (w : 0 ≤ W) : 0 ≤ totalPrice D W :=
  add_nonneg (signPrice_nonneg d) (mul_nonneg (by positivity) (graphPrice_nonneg w))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.eventual_fit
#print axioms XuGap.MagneticGrid.fits_budget
#print axioms XuGap.MagneticGrid.total_price_pos
