import TimeForms.Equivalent

/-! A common suffix can be appended to equivalent label blocks. -/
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

def matchesAt (P : FieldNodes.Points) (p q : Mark) :=
  p.2 = q.2 ∧ p.1 - q.1 ∈ FieldNodes.null P

theorem equivalent (a : FieldNodes.PointClauses S P o) (h : FieldNodes.Ordered u)
    (e : List.Forall₂ (matchesAt P) u v) : FieldNodes.val S u = FieldNodes.val S v := by
  obtain ⟨V,rfl,q⟩ := LatticeDag.Xi.forall₂_fn u.get v (by rwa [List.ofFn_get] :
    List.Forall₂ (matchesAt P) (List.ofFn u.get) v)
  have t : (fun i => (V i).2) = fun i => (u.get i).2 := funext fun i => (q i).1.symm
  rw [ofFn_val,t]
  exact labels a (as_time h) _ _ fun i => (q i).2

theorem same_suffix (e : List.Forall₂ (matchesAt P) u v) (w : Word) :
    List.Forall₂ (matchesAt P) (u ++ w) (v ++ w) := by
  induction e with
  | nil =>
    simp only [List.nil_append]
    induction w with
    | nil => exact .nil
    | cons p w ih => exact .cons ⟨rfl,by simp⟩ ih
  | cons a _ ih => exact .cons a ih

def agreesMod (o o' : FieldNodes.Ops) (P : FieldNodes.Points) :=
  ∀ V, o.star V - o'.star V ∈ FieldNodes.null P

theorem pair_marks (e : agreesMod o o' P)
    (a : FieldNodes.Reflected o w u) (b : FieldNodes.Reflected o' w v) :
    List.Forall₂ (matchesAt P) u v := by
  refine List.forall₂_reverse_iff.mp ?_
  unfold FieldNodes.Reflected at a b
  generalize u.reverse = x at *
  generalize v.reverse = y at *
  induction a generalizing y with
  | nil => cases b; exact .nil
  | @cons p q a x h _ ih =>
    cases b with
    | @cons _ r _ y g k =>
      refine .cons ⟨?_,?_⟩ (ih y k)
      · ext z
        have l := (h.2 (FieldNodes.flip z)).trans (g.2 (FieldNodes.flip z)).symm
        rwa [FieldNodes.flip_flip] at l
      rw [h.1,g.1]
      exact e _

#print axioms TimeForms.matchesAt
#print axioms TimeForms.equivalent
#print axioms TimeForms.same_suffix
#print axioms TimeForms.agreesMod
#print axioms TimeForms.pair_marks

end TimeForms
end
