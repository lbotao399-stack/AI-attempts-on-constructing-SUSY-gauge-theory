import XuGap.ForwardSpin
import XuGap.ActualU1AdjointAlgebraU01

/-!
# Changing frames at every actual endpoint
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdjointAlgebraU01
namespace XuGap.Forward

variable {m n : ℕ}

def changeFrame (g : Site n → SU2) : Op n := fun i j =>
  if i.1 = j.1 ∧ i.2.1 = j.2.1 then adMatrix (g i.1) i.2.2 j.2.2 else 0

def siteBlock (B : Stencil m n) (x : Site m) (y : Site n) : Mat3 :=
  fun a b => (B (x,a) (y,b) : ℂ)

theorem left_frame (g : Site m → SU2) (B : Block m n) (i : Slot m) (j : Slot n) :
    (changeFrame g * B) i j =
      ∑ a, adMatrix (g i.1) i.2.2 a * B (i.1,i.2.1,a) j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single i.1]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single i.2.1]
    · simp [changeFrame]
    · intro a _ ha
      simp [changeFrame,Ne.symm ha]
    · simp
  · intro x _ hx
    simp [changeFrame,Ne.symm hx]
  · simp

theorem right_frame (B : Block m n) (g : Site n → SU2) (i : Slot m) (j : Slot n) :
    (B * changeFrame g) i j =
      ∑ a, B i (j.1,j.2.1,a) * adMatrix (g j.1) a j.2.2 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single j.1]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single j.2.1]
    · simp [changeFrame]
    · intro a _ ha
      simp [changeFrame,ha]
    · simp
  · intro x _ hx
    simp [changeFrame,hx]
  · simp

theorem full_frame (g : Site m → SU2) (h : Site n → SU2) {B C : Stencil m n}
    (he : ∀ x y, siteBlock C x y * adMatrix (h y) = adMatrix (g x) * siteBlock B x y) :
    spinBlind C * changeFrame h = changeFrame g * spinBlind B := by
  ext i j
  rw [left_frame,right_frame]
  by_cases hs : i.2.1 = j.2.1
  · simpa only [spinBlind,hs,ite_true,Matrix.mul_apply,siteBlock] using
      congrFun (congrFun (he i.1 j.1) i.2.2) j.2.2
  · simp [spinBlind,hs]

theorem change_identity (n : ℕ) : changeFrame (fun _ : Site n => 1) = 1 := by
  ext i j
  simp only [changeFrame,adjoint_one,Matrix.one_apply,Prod.ext_iff]
  split_ifs <;> simp_all

#print axioms XuGap.Forward.changeFrame
#print axioms XuGap.Forward.siteBlock
#print axioms XuGap.Forward.left_frame
#print axioms XuGap.Forward.right_frame
#print axioms XuGap.Forward.full_frame
#print axioms XuGap.Forward.change_identity

end XuGap.Forward
