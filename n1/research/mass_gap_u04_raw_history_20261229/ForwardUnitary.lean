import XuGap.ForwardFrames

/-!
# Frame normalization on every fine slot, including paired rows
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Forward

variable {n : ℕ} (g h : Site n → SU2)

theorem frame_product :
    changeFrame g * changeFrame h = changeFrame (fun x => g x * h x) := by
  ext i j
  rw [left_frame]
  by_cases he : i.1 = j.1 ∧ i.2.1 = j.2.1
  · simp only [changeFrame,he,and_self,ite_true,adjoint_mul,Matrix.mul_apply]
  · simp [changeFrame,he]

theorem frame_inverse :
    changeFrame (fun x => (g x)⁻¹) = star (changeFrame g) := by
  ext i j
  change changeFrame _ i j = star (changeFrame g j i)
  by_cases he : i.1 = j.1 ∧ i.2.1 = j.2.1
  · simp only [changeFrame,he.1,he.2,and_self,ite_true,adjoint_inverse]
    rfl
  · have he' : ¬(j.1 = i.1 ∧ j.2.1 = i.2.1) := fun h' => he ⟨h'.1.symm,h'.2.symm⟩
    simp [changeFrame,he,he']

theorem frame_unitary :
    star (changeFrame g) * changeFrame g = 1 ∧ changeFrame g * star (changeFrame g) = 1 := by
  rw [← frame_inverse,frame_product,frame_product]
  simp only [inv_mul_cancel,mul_inv_cancel,change_identity,and_self]

def frameStencil : Stencil n n := fun i j =>
  if i.1 = j.1 then adjColor (g i.1) i.2 j.2 else 0

theorem as_stencil : changeFrame g = spinBlind (frameStencil g) := by
  ext i j
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2.1 = j.2.1 <;>
    simp [changeFrame,spinBlind,frameStencil,adMatrix,h1,h2]

theorem partner_frame (u : Test (Slot n)) :
    partner (u ᵥ* star (changeFrame g)) = partner u ᵥ* star (changeFrame g) := by
  rw [← frame_inverse,as_stencil,spin_partner]

variable {m : ℕ} {A A' : Block m n} {u : Test (Slot m)} (f : Site m → SU2)

theorem pull_frame (u : Test (Slot m))
    (hp : A' * changeFrame g = changeFrame f * A) :
    (u ᵥ* star (changeFrame f)) ᵥ* A' = (u ᵥ* A) ᵥ* star (changeFrame g) := by
  have h1 : A' = (changeFrame f * A) * star (changeFrame g) := by
    rw [← hp,Matrix.mul_assoc,(frame_unitary g).2,Matrix.mul_one]
  rw [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,h1,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,(frame_unitary f).1,Matrix.one_mul]

#print axioms XuGap.Forward.frame_product
#print axioms XuGap.Forward.frame_inverse
#print axioms XuGap.Forward.frame_unitary
#print axioms XuGap.Forward.frameStencil
#print axioms XuGap.Forward.as_stencil
#print axioms XuGap.Forward.partner_frame
#print axioms XuGap.Forward.pull_frame

end XuGap.Forward
