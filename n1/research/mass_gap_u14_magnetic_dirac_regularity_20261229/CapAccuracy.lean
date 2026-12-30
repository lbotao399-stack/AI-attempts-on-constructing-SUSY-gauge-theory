import Regularity.FixedProfile
import Regularity.PatchOrder
import Regularity.TwoScales

/-!
# Resolved paired profiles in a moving wide Wilson patch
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

variable {N : ℕ} {W : ℝ}

theorem capBox_norm (p : 0 < δ) (h : a ∈ box) : ‖capBox a δ‖ = 1 := by
  have y := (capBox a δ).norm_coe_le_norm ⟨a,h⟩
  change ‖cap a δ a‖ ≤ _ at y
  rw [cap_plateau p (by rw [dist_self];positivity),norm_one] at y
  exact (capBox_small _ _).antisymm y

def intercept (s : Selection) := readRate s (fineCost*uniform_color.choose*chartPrice s)
def gradient (s : Selection) := (1536/s.ε)*meshSlope

theorem turn_cost (d : 0 < D) (k : 0 < c) (p : 0 < δ) (r : δ < 1/2)
    (e : 0 < M) (i : referenceStart s ≤ n)
    (u : simultaneousCost c D (intercept s) (gradient s) < (n:ℝ)*δ^(N+2))
    (j : simultaneousCost c D (intercept s) (gradient s) < (M:ℝ)*δ^N)
    (v : ∀ n : ℕ, ∀ a : Vec, ∀ δ : ℝ, 0 < δ →
      resolves n (capBox a δ) (oscillation D δ n))
    (x : a ∈ box) (y : b ∈ box) :
    chartAccuracy s (meshCost (chartPrice s) (M:ℝ)⁻¹ n) n
      (capBox a δ) (capBox b δ) (c*δ^N/2) := by
  have z : δ ≤ 1 := by linarith
  obtain ⟨a₀,a₁⟩ := tolerance_small p z k N
  have h := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos n)
  obtain ⟨b₀,b₁⟩ := bound_scales p z k d h (Nat.cast_pos.mpr e) u j
  refine ⟨i,_,a₀,?_,fun l m q => (v n a δ p l m q).trans b₀,
    fun l m q => (v n b δ p l m q).trans b₀,?_⟩
  · rw [capBox_norm p x,capBox_norm p y,max_self]
    exact a₁
  rw [ball_rate s _ _ (chart_positive s).le (by positivity)]
  exact b₁

#print axioms XuGap.MagneticGrid.Regularity.capBox_norm
#print axioms XuGap.MagneticGrid.Regularity.intercept
#print axioms XuGap.MagneticGrid.Regularity.gradient
#print axioms XuGap.MagneticGrid.Regularity.turn_cost

end XuGap.MagneticGrid.Regularity
