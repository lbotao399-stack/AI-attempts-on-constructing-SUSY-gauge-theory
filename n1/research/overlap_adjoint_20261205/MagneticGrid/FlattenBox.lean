import SquareWindows
import FlatSteps

/-!
# A change of lattice coordinates preserving the counting norm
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

def signedCoord (b : Bool) (y : ZMod n) : ZMod n := if b then -y else y

omit [NeZero n] in
theorem signed_twice (b : Bool) (y : ZMod n) : signedCoord b (signedCoord b y)=y := by
  cases b <;> simp [signedCoord]

def fromFlat (b : Bool) (n : ℕ) [NeZero n] : FlatSite n ≃ Box4 n where
  toFun x := ((x 0,signedCoord b (x 1)),(-x 2,signedCoord b (x 3)))
  invFun x := ![x.1.1,signedCoord b x.1.2,-x.2.1,signedCoord b x.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> simp [signed_twice]
  right_inv x := by simp [signed_twice]

def rearrange {α β : Type} [Fintype α] [Fintype β] (p : β ≃ α) :
    Section α →ₗ[ℂ] Section β where
  toFun v := asSite.symm fun x => v (p x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rearrange_apply {α β : Type} [Fintype α] [Fintype β] (p : β ≃ α)
    (v : Section α) (x : β) : rearrange p v x = v (p x) := rfl

theorem rearrange_norm {α β : Type} [Fintype α] [Fintype β] (p : β ≃ α)
    (v : Section α) : ‖rearrange p v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Equiv.sum_comp p (fun x => ‖v x‖^2)

theorem rearrange_spin {α β : Type} [Fintype α] [Fintype β] (p : β ≃ α) :
    spinLinear (rearrange p) := fun _ _ => rfl

theorem plain_forward (i : Fin 4) (v : Layer n) (x : Box4 n) :
    plainStep n i v x = v (x+unitOffset n i) := zero_phase _ _ _

theorem plain_backward (i : Fin 4) (v : Layer n) (x : Box4 n) :
    (plainStep n i).symm v x = v (x-unitOffset n i) := by
  rw [plainStep,unweighted,weighted_back,inv_one,one_smul]
  exact congrArg (asSite v) (sub_eq_add_neg x _).symm

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.signed_twice
#print axioms XuGap.MagneticGrid.rearrange_apply
#print axioms XuGap.MagneticGrid.rearrange_norm
#print axioms XuGap.MagneticGrid.rearrange_spin
#print axioms XuGap.MagneticGrid.plain_forward
#print axioms XuGap.MagneticGrid.plain_backward
