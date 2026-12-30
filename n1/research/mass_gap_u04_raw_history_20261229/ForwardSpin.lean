import XuGap.RetainedRows

/-!
# Real colour and site stencils between different lattice sizes

Every spin matrix intertwines. In particular the same stencil
transports a line and its quaternionic partner.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied XuGap.OriginalMeasure.Occupied.Mass
namespace XuGap.Forward

abbrev Space (m : ℕ) := Site m × Fin 3
abbrev Stencil (m n : ℕ) := Matrix (Space m) (Space n) ℝ
abbrev Block (m n : ℕ) := Matrix (Slot m) (Slot n) ℂ

variable {m n : ℕ} (B : Stencil m n)

def spinBlind : Block m n := fun i j =>
  if i.2.1 = j.2.1 then (B (i.1,i.2.2) (j.1,j.2.2) : ℂ) else 0

theorem spin_blind_real (i : Slot m) (j : Slot n) :
    conj (spinBlind B i j) = spinBlind B i j := by
  simp only [spinBlind]
  split <;> simp

theorem spin_intertwines (M : Matrix (Fin 4) (Fin 4) ℂ) :
    liftSpin M * spinBlind B = spinBlind B * liftSpin M := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rw [Finset.sum_eq_single (i.1,j.2.1,i.2.2),Finset.sum_eq_single (j.1,i.2.1,j.2.2)]
  · simp only [liftSpin,spinBlind,ite_true,and_self]
    exact mul_comm _ _
  · rintro ⟨u,b,a⟩ _ h
    by_cases hb : i.2.1 = b
    · rw [show liftSpin M (u,b,a) j = 0 from if_neg (by
        rintro ⟨rfl,rfl⟩
        exact h (by simp [hb])),mul_zero]
    · rw [show spinBlind B i (u,b,a) = 0 from if_neg hb,zero_mul]
  · simp
  · rintro ⟨u,b,a⟩ _ h
    by_cases hb : b = j.2.1
    · rw [show liftSpin M i (u,b,a) = 0 from if_neg (by
        rintro ⟨rfl,rfl⟩
        exact h (by simp [hb])),zero_mul]
    · rw [show spinBlind B (u,b,a) j = 0 from if_neg hb,mul_zero]
  · simp

theorem spin_partner (u : Test (Slot m)) :
    partner (u ᵥ* spinBlind B) = partner u ᵥ* spinBlind B := by
  have e : (fun i => conj ((u ᵥ* spinBlind B) i)) = (fun i => conj (u i)) ᵥ* spinBlind B := by
    funext j
    simp only [Matrix.vecMul,dotProduct,map_sum,map_mul,spin_blind_real]
  rw [partner,e,partner,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,spin_intertwines]

#print axioms XuGap.Forward.Space
#print axioms XuGap.Forward.Stencil
#print axioms XuGap.Forward.Block
#print axioms XuGap.Forward.spinBlind
#print axioms XuGap.Forward.spin_blind_real
#print axioms XuGap.Forward.spin_intertwines
#print axioms XuGap.Forward.spin_partner

end XuGap.Forward
