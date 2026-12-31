import TimeForms.Leaves

/-! Replacing a finite tuple of labels by representatives modulo null fields. -/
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
variable {o' : FieldNodes.Ops} {C : ℝ}

theorem null_arguments (P : FieldNodes.Points) (h : Injective x) (A B : Fin k → Label)
    (q : ∀ j, A j - B j ∈ FieldNodes.null P) : P k x A = P k x B := by
  suffices z : ∀ s : Finset (Fin k), ∀ U : Fin k → Label,
      (∀ j ∈ s, U j = A j) → (∀ j ∉ s, U j = B j) → P k x U = P k x B from
    z Finset.univ A (by simp) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U _ e
    rw [show U = B from funext fun j => e j (by simp)]
  | @insert i s hi ih =>
    intro U a b
    have y := ih (Function.update U i (B i))
    have z : P k x (Function.update U i (B i)) = P k x B := by
      apply y
      · intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)),a _ (Finset.mem_insert_of_mem hj)]
      intro j hj
      by_cases e : j = i
      · subst j; simp
      rw [Function.update_of_ne e,b j (by simp [e,hj])]
    have t := q i k i U x h
    rw [MultilinearMap.map_update_sub, ← a i (Finset.mem_insert_self _ _),Function.update_eq_self,z] at t
    exact sub_eq_zero.mp t

theorem labels (a : FieldNodes.PointClauses S P o)
    (h : TimeOrdered f) (A B : Fin k → Label)
    (q : ∀ j, A j - B j ∈ FieldNodes.null P) : S k A f = S k B f := by
  rw [a.kernel _ _ _ h, a.kernel _ _ _ h]
  congr 1
  funext x
  by_cases e : ∏ j, f j (x j) = 0
  · simp [e]
  have b : Injective x :=
    ordered_injective h fun j => subset_tsupport _ ((Finset.prod_ne_zero_iff.mp e) _ (Finset.mem_univ j))
  rw [null_arguments P b A B q]

#print axioms TimeForms.null_arguments
#print axioms TimeForms.labels

end TimeForms
end
