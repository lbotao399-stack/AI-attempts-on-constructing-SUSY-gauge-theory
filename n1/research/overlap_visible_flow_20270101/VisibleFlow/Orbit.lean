import VisibleFlow.Average
import VisibleFlow.Seen

/-! Only the four raw inputs in the orbit need to pass. The lift has exactly the same retained data at the specified input. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace VisibleFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X]
variable (T : Tests X V)
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
variable (G : Module.End ℂ Y) (F : Y →ₗ[ℂ] Responses X) {d : ℕ}

def complete := average (period T).act G F

theorem complete_turn {v : Y} (e : G (G (G (G v))) = v) :
    (period T).act (complete T G F v) = complete T G F (G v) :=
  transport _ G F e (act_four T _)

def Pass (d : ℕ) (v : Y) : Prop := Seen T d (T.act (F v)) (F (G v))

theorem retained {v : Y} (e : G (G (G (G v))) = v)
    (a : Pass T G F d (G v)) (b : Pass T G F d (G (G v)))
    (c : Pass T G F d (G (G (G v)))) :
    Seen T d (complete T G F v) (F v) := by
  let A := (period T).act
  have t : ∀ u, Pass T G F d u → Seen T d (A (F u)) (F (G u)) :=
    fun u p => (same_rotation T d (F u)).trans p
  have u : Seen T d (A (F (G (G (G v))))) (F v) := by
    have z := t _ c
    rwa [e] at z
  have w : Seen T d (A (A (F (G (G v))))) (F v) := (t _ b).turn.trans u
  have r : Seen T d (A (A (A (F (G v))))) (F v) := (t _ a).turn.turn.trans w
  change Seen T d (average A G F v) (F v)
  unfold Seen at u w r ⊢
  rw [average_at,map_smul,map_add,map_add,map_add,u,w,r]
  module

theorem complete_iff (e : ∀ v, G (G (G (G v))) = v) :
    (∀ v, Pass T G F d v) ↔ ∀ v, Seen T d (complete T G F v) (F v) := by
  constructor
  · exact fun v x => retained T G F (e x) (v _) (v _) (v _)
  · intro h x
    have r := (h x).turn
    rw [complete_turn T G F (e x)] at r
    exact ((same_rotation T d (F x)).symm.trans r.symm).trans (h (G x))

end VisibleFlow

#print axioms VisibleFlow.complete_turn
#print axioms VisibleFlow.retained
#print axioms VisibleFlow.complete_iff
