import NativeLink
import LinkChange
import XuGap.ActualNativeFinitePath

/-!
# The double seam cancels exactly in the adjoint square
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul)
open XuGap.ActualNativeSpinColorLift
variable {n : ℕ} [NeZero n]
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (plaquette)
open scoped Matrix.L2OpNorm

theorem rotate_minus (M : Mat) (v : Fiber) : rotate (-M) v = rotate M v := by
  simp only [rotate,neg_mul,star_neg,mul_neg,neg_neg]

theorem crossing_rotate (k l : Shift) (u : U) (v : Fiber) :
    rotate (↑(crossing k l * u)) v = rotate (u:Mat) v := by
  have t (a : ℤ) : centralMinus ^ (2*a) = 1 := by
    rw [zpow_mul,show centralMinus^(2:ℤ) = 1 by norm_cast; exact centralMinus_sq,one_zpow]
  unfold crossing
  rcases Int.even_or_odd' (k 0*l 1-l 0*k 1) with ⟨a,e|e⟩
  · rw [e,t,one_mul]
  · rw [e,zpow_add,t,one_mul,zpow_one]
    change rotate ((-1:Mat)*(u:Mat)) v = _
    rw [neg_one_mul,rotate_minus]

theorem cover_SU (A : Config n) (x : Site n) (i j : Fin 4) :
    SU (coverSquare A x i j) := by
  unfold coverSquare
  exact SU_mul (SU_mul (SU_mul (special_link _)
    (SU_mul (SU_mul (gamma_SU _) (special_link _)) (SU_inv (gamma_SU _))))
    (SU_inv (SU_mul (SU_mul (gamma_SU _) (special_link _)) (SU_inv (gamma_SU _)))))
    (SU_inv (special_link _))

def squareLink (A : Config n) (x : Site n) (i j : Fin 4) : SU2 :=
  A (x,i) * A (advance x i,j) * (A (advance x j,i))⁻¹ * (A (x,j))⁻¹

theorem square_read (A : Config n) (x : Site n) (i j : Fin 4) (ne : i ≠ j) (v : Fiber) :
    fiberAct (squareLink (seam A) x i j) v =
      fiberAct (special (coverSquare A x i j) (cover_SU A x i j)) v := by
  rw [←physical_rotation,show fundamental (squareLink (seam A) x i j) =
    plaquette (seam A) x i j from rfl,plaquette_conversion A x i j ne,crossing_rotate,rotate_actual _
      (cover_SU A x i j)]

def around (A : Config n) (x : FlatSite n) (s t : Step) :=
  gridPath n (nativeStep A) x [s,t,opposite s,opposite t]

theorem around_eq (A : Config n) (x : FlatSite n) (s t : Step) :
    around A x s t =
      nativeStep A x s * nativeStep A (torusShift n x (stepVector s)) t *
      star (nativeStep A (torusShift n x (stepVector t)) s) * star (nativeStep A x t) := by
  rw [around,gridPath,gridPath,gridPath,gridPath,gridPath,mul_one,shift_ab x s t,
    shift_back,native_star,native_star]
  simp only [mul_assoc]

theorem around_forward (A : Config n) (x : Site n) (i j : Fin 4) :
    around A (neutralSite n x) (turnStep (i,true)) (turnStep (j,true)) =
      colorLift (adMatrix (squareLink A x i j)) := by
  rw [around_eq,shift_forward,shift_forward,nativeStep_at,nativeStep_at,nativeStep_at,
    nativeStep_at,link_star,link_star]
  simp only [squareLink,adjoint_mul,colorLift_mul,carry,↓reduceIte]

theorem around_price (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (A : Config n),
      A ∈ patch (reference ε n) ((n:ℝ)⁻¹^4) → ∀ (x : Site n) (i j : Fin 4),
      ‖around (seam A) (neutralSite n x) (turnStep (i,true)) (turnStep (j,true))-1‖ ≤
        C*(n:ℝ)⁻¹^2 := by
  obtain ⟨c,hc,g⟩ := uniform_color
  obtain ⟨d,hd,b⟩ := patch_bound ε
  refine ⟨c*d,by positivity,?_⟩
  intro n _ A p x i j
  rw [around_forward]
  by_cases ne : i=j
  · subst j
    rw [squareLink,mul_inv_cancel_right,mul_inv_cancel,adjoint_one,colorLift_one,sub_self,norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,color_is_link,
    square_read A x i j ne]
  have t := g (special (coverSquare A x i j) (cover_SU A x i j)) 1 v
  rw [fiber_one] at t
  refine t.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b n A p x i j ne) hc.le

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.rotate_minus
#print axioms XuGap.MagneticGrid.crossing_rotate
#print axioms XuGap.MagneticGrid.cover_SU
#print axioms XuGap.MagneticGrid.square_read
#print axioms XuGap.MagneticGrid.around_eq
#print axioms XuGap.MagneticGrid.around_forward
#print axioms XuGap.MagneticGrid.around_price
