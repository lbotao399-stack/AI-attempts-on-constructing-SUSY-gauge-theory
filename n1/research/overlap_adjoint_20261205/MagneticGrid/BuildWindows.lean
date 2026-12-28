import WindowPrice
import FlattenBox

/-!
# Four flat charts for both complex charges
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI gammaCLM)
open XuGap.NativeSmoothBandSpin947
variable {n : ℕ} [NeZero n]

variable {r m t d : ℕ} [NeZero r] [NeZero t]
variable (h : n=m*r) (g : n=d*t)

theorem rearrange_move {α β : Type} [Fintype α] [Fintype β] (p : β ≃ α)
    {R : Section α →ₗ[ℂ] Section α} {T U : Directions (Section α)}
    {S : Directions (Section β)} {a : ℝ} (e : stepPrice R T U a)
    (q : ∀ i v, rearrange p (U i v) = S i (rearrange p v)) :
    stepPrice ((rearrange p).comp R) T S a := by
  intro i u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,←q,←map_sub,rearrange_norm]
  exact e i _

theorem flat_oriented (b : Bool) (i : Fin 4) (v : Layer n) :
    rearrange (fromFlat b n) (oriented b (uncharged n) i v) =
      flatSteps n i (rearrange (fromFlat b n) v) := by
  apply PiLp.ext
  intro x
  rw [flat_apply,rearrange_apply,rearrange_apply]
  cases b <;> fin_cases i <;>
    simp [oriented,reverseTwo,reverseAxis,uncharged,plain_forward,plain_backward] <;>
    apply congrArg (asSite v) <;>
    simp [fromFlat,signedCoord,coordinateStep,unitOffset,sub_eq_add_neg,add_comm]

def boxWindows (hm : m ≤ 2) (hd : d ≤ 2) (b : Bool) :
    FlatWindows (oriented b (boxSteps h g)) n where
  view i j := (rearrange (fromFlat b n)).comp (viewWeight m d i j)
  bound i j u := by
    rw [LinearMap.comp_apply,rearrange_norm]
    exact weigh_norm _ (square_le (m:ZMod n) (-(d:ZMod n)) i j) u
  collect u c hc a := by
    simp only [LinearMap.comp_apply,rearrange_norm] at a
    exact weigh_collect _ (square_ge (m:ZMod n) (-(d:ZMod n))) u c hc a
  near i j := rearrange_move _ (compare_oriented h g hm hd i j b) (flat_oriented b)
  linear i j := by
    intro f u
    simp only [LinearMap.comp_apply,viewWeight,weigh_spin _ f u,rearrange_spin _ f]

theorem charged_bounds (hm : m ≤ 2) (hd : d ≤ 2) (b : Bool) (k : ℕ) :
    DifferenceBounds (oriented b (boxSteps h g)) (fullWord (oriented b (boxSteps h g)) k)
      gradientCost (n:ℝ)⁻¹ :=
  word_bounds (boxWindows h g hm hd b) (charged_spin h g b) (charged_plaquettes h g hm hd b) k

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.rearrange_move
#print axioms XuGap.MagneticGrid.flat_oriented
#print axioms XuGap.MagneticGrid.charged_bounds
