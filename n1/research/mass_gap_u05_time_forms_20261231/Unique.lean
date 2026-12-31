import TimeForms.Difference

/-! Uniqueness of the point representative on all distinct tuples, even at equal Euclidean times. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}
open LatticeDag.ChargeWitness
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q} {y₀ : E4}

theorem empty_weight (a : FieldNodes.PointClauses S P o) (A : Fin 0 → Label) (x : Fin 0 → E4) :
    ((volume.real (Set.univ : Set (Fin 0 → E4)) : ℝ) : ℂ) * P 0 x A = 1 := by
  have h : TimeOrdered (fun _ : Fin 0 => (0:Test)) :=
    ⟨fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  have e := a.kernel 0 A _ h
  have c : (fun y => P 0 y A) = fun _ : Fin 0 → E4 => P 0 x A :=
    funext fun y => congrArg (fun z => P 0 z A) (Subsingleton.elim y x)
  simpa [a.empty,c,integral_const] using e.symm

theorem unique_point {P' : FieldNodes.Points}
    (a : FieldNodes.PointClauses S P o) (b : FieldNodes.PointClauses S P' o)
    (h : Injective x) (A : Fin k → Label) : P k x A = P' k x A := by
  by_cases e : k = 0
  · subst k
    have g := empty_weight a A x
    have t := empty_weight b A x
    exact mul_left_cancel₀ (left_ne_zero_of_mul (g ▸ one_ne_zero)) (g.trans t.symm)
  have u : (⊤ : Submodule ℂ Label) ≤ FieldNodes.null (difference P P') := by
    refine ordered_nullspace (difference_clauses a b) ⊤ (fun _ _ => Submodule.mem_top) ?_
    intro w p _ hp _
    have q : w.length ≠ 0 := List.length_pos_of_mem hp |>.ne'
    simp [FieldNodes.val,emptyPart,q]
  let j : Fin k := ⟨0, Nat.pos_of_ne_zero e⟩
  have z := u (show A j ∈ (⊤ : Submodule ℂ Label) from Submodule.mem_top)
  have t := z k j A x h
  simpa [sub_eq_zero,Function.update_eq_self,difference,e] using t

#print axioms TimeForms.empty_weight
#print axioms TimeForms.unique_point

end TimeForms
end
