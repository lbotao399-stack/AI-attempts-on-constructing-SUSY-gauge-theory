import LocalRows.Tangent

/-! For a finite signed path one can set every unread link to the identity. The value and all marked occurrences agree as entire functions, so the speed only uses directions on the actual reads. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open PatchGap (value tangent word linear impulse adj)
open PhysicalWindows (Coordinate)
variable {n : ℕ} {V : E → Config n}
    {p : List (Link n × Bool)} {q : Link n × Bool} {z : Coordinate n}

open PatchGap (possible)
variable {u : Finset (Link n)} {U W : Config n}

def restrict (u : Finset (Link n)) (U : Config n) (e : Link n) := if e ∈ u then U e else 1

theorem same_word (a : ∀ e ∈ u, U e = W e) (b : possible p ⊆ u) (z : Coordinate n) :
    word U p = word W p ∧ linear U z p = linear W z p := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons e p ih =>
    have r := ih (fun i hi => b (by simp only [possible,List.map_cons,List.toFinset_cons]
                                    exact Finset.mem_insert_of_mem hi))
    have k := a e.1 (b (by simp [possible]))
    simp only [word,linear,r.1,r.2,tangent,value,k,and_self]

theorem same_value (a : ∀ e ∈ u, U e = W e) (b : possible p ⊆ u) :
    word U p = word W p := by
  cases p with
  | nil => rfl
  | cons q p => exact (same_word a b (q.1,0)).1

include ht hd in
theorem restrict_jet (a : 2 ≤ A)
    (h : ∀ e ∈ u, Jet N x t D A (fun y => fundamental (V y e))) (e : Link n) :
    Jet N x t D A (fun y => fundamental (restrict u (V y) e)) := by
  by_cases k : e ∈ u
  · simp only [restrict,if_pos k]
    exact h e k
  simp only [restrict,if_neg k]
  exact (frozen ht hd _).enlarge ht hd a

theorem restricted (u : Finset (Link n)) (U : Config n) :
    ∀ e ∈ u, U e = restrict u U e := fun _ he => (if_pos he).symm

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.restrict
#print axioms XuGap.LocalRows.same_word
#print axioms XuGap.LocalRows.same_value
#print axioms XuGap.LocalRows.restrict_jet
#print axioms XuGap.LocalRows.restricted
