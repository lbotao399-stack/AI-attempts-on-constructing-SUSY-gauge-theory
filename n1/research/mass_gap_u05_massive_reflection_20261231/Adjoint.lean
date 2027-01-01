import MassBridge.Beside

/-! Identify the physical time reflection in the field graph, including reversal, complex conjugation and the distinguished coordinate. -/
noncomputable section
namespace MassBridge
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
variable {G : Set Label} {A : Fin k → Fin k → ℂ}
variable {o : FieldNodes.Ops}

theorem flip_time (x : E4) : FieldNodes.flip x = BoundsSplit.flip 0 x := by
  ext μ
  rw [FieldNodes.flip,FieldNodes.e0,PiLp.sub_apply,PiLp.smul_apply,flip_apply,
    EuclideanSpace.single_apply,smul_eq_mul]
  by_cases e : μ = 0
  · subst μ
    simp
    ring
  simp [e,Ne.symm e]

def Agrees (o : FieldNodes.Ops) (D : Notes tr) : Prop := ∀ V, o.star V = D.θ 0 V

theorem flipped_mark (h : Agrees o D) (p q : Mark)
    (t : q.1 = o.star p.1 ∧ ∀ x, q.2 (FieldNodes.flip x) = star (p.2 x)) :
    q = reflM D.θ 0 p := by
  refine Prod.ext (t.1.trans (h _)) ?_
  ext x
  have e := t.2 (BoundsSplit.flip 0 x)
  rw [flip_time,flip_flip] at e
  exact e

theorem flip_list (h : Agrees o D) (u v : Word)
    (s : List.Forall₂
      (fun p q : Mark => q.1 = o.star p.1 ∧ ∀ x, q.2 (FieldNodes.flip x) = star (p.2 x)) u v) :
    v = u.map (reflM D.θ 0) := by
  induction s with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,flipped_mark h _ _ a,ih]

theorem time_reflected (h : Agrees o D) (a : FieldNodes.Reflected o u v) :
    v = reflW D.θ 0 u := by
  have e := congrArg List.reverse (flip_list h u v.reverse a)
  rwa [List.reverse_reverse] at e

theorem star_twice (h : Agrees o D) (l : ∀ μ V, D.θ μ V = lrefl (μ-1) V) (V : Label) :
    o.star (o.star V) = V := by
  rw [h,h,l,l,lrefl_lrefl]

#print axioms MassBridge.flip_time
#print axioms MassBridge.Agrees
#print axioms MassBridge.flipped_mark
#print axioms MassBridge.flip_list
#print axioms MassBridge.time_reflected
#print axioms MassBridge.star_twice

end MassBridge
end
