import VisibleFlow.Spill

/-! The weight-eight pivot is a shear in the two distinguished rows. Its inverse reverses this shear. Both formulas are independent of the choice of the band. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

open LevelFlow (mainBlock restBlock)
open scoped Classical
variable {P : Symbol} (h : AtOrigin P)

theorem before_eight {n : ℕ} (p : 0 < n) (u : n ≤ 7) :
    (flat P h).build coupled 7 n = changed n :=
  (normalized_build (T := flat P h) (B := coupled)
    (fun _ _ v => by rw [earlier (Nat.lt_succ.mpr v)]; exact norm_changed h _) p u).trans
      (earlier (Nat.lt_succ.mpr u))

theorem previous : OnMenu (flat P h).read ((flat P h).build coupled 7) false 8 := by
  intro i
  have z := before_eight h (valid i).1 (Nat.le_of_lt_succ (reduced i))
  have g := norm_changed h (level i)
  rw [← z] at g
  exact normalized_iff.mp g

def subtractRow (v : DataAt 8) := v - raiseRow (lowerRow v)

def addRow (v : DataAt 8) := v + raiseRow (lowerRow v)

theorem block8 (v : DataAt 8) :
    mainBlock (flat P h) coupled 8 v = subtractRow v := by
  apply eliminate (B := coupled) (C := flatColumn) (by decide : 0 < 6)
    (by decide : 6 < 8) (previous h) (normalized_iff.mpr (flat_valid h 8)) v _ (lowerRow v)
  rw [before_eight h (by decide : 0 < 6) (by decide),at_six,at_eight,subtractRow,map_sub]
  abel

theorem inverse8 : LeftInverse addRow (mainBlock (flat P h) coupled 8) ∧
    RightInverse addRow (mainBlock (flat P h) coupled 8) := by
  constructor <;> intro v <;> rw [block8] <;>
    simp [subtractRow,addRow,map_add,map_sub,nilpotent]

theorem works_eight : (flat P h).works coupled 8 := by
  intro k e
  by_cases a : k < 7
  · exact works_seven h k a
  · have u : k = 7 := by omega
    subst k
    exact ⟨(inverse8 h).1.injective,(inverse8 h).2.surjective⟩

end VisibleFlow

#print axioms VisibleFlow.before_eight
#print axioms VisibleFlow.previous
#print axioms VisibleFlow.block8
#print axioms VisibleFlow.inverse8
#print axioms VisibleFlow.works_eight
