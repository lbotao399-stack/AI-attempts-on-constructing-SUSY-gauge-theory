import TimeForms.LongTime

/-! An insertion in the label null space kills every ordered correlation. -/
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

theorem null_smearing (a : FieldNodes.PointClauses S P o)
    (h : TimeOrdered f) {j : Fin k} (q : A j ∈ FieldNodes.null P) :
    S k A f = 0 := by
  rw [a.kernel k _ _ h]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  change P k x A * ∏ j, f j (x j) = 0
  by_cases e : ∏ j, f j (x j) = 0
  · rw [e,mul_zero]
  have b : Injective x :=
    ordered_injective h fun j => subset_tsupport _ ((Finset.prod_ne_zero_iff.mp e) _ (Finset.mem_univ j))
  have u := q k j A x b
  rw [Function.update_eq_self] at u
  rw [u,zero_mul]

theorem null_word (a : FieldNodes.PointClauses S P o) (h : FieldNodes.Ordered w)
    {p : Mark} (hp : p ∈ w) (q : p.1 ∈ FieldNodes.null P) :
    FieldNodes.val S w = 0 := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
  exact null_smearing a (A := fun i => (w.get i).1) (as_time h) (j := j) q

theorem reflected (e : Agrees o D) (w : Word) :
    FieldNodes.Reflected o w (reflW D.θ 0 w) := by
  rw [FieldNodes.Reflected,reflW,List.reverse_reverse]
  induction w with
  | nil => exact .nil
  | cons p w ih =>
    refine .cons ⟨(e p.1).symm,?_⟩ ih
    intro x
    change star (p.2 (BoundsSplit.flip 0 (FieldNodes.flip x))) = star (p.2 x)
    rw [flip_time,flip_flip]

theorem null_pull (a : FieldNodes.PointClauses S P o) (e : Agrees o D) (z : Reality S o)
    (h : FieldNodes.Ordered w) {p : Mark} (hp : p ∈ w) (q : o.star p.1 ∈ FieldNodes.null P) :
    FieldNodes.val S w = 0 := by
  have b : reflM D.θ 0 p ∈ reflW D.θ 0 w := List.mem_reverse.mpr (List.mem_map_of_mem hp)
  rw [e] at q
  have u := null_word a (reflect_ordered D h) b q
  rw [z w _ h (reflected e w),star_eq_zero] at u
  exact u

#print axioms TimeForms.null_smearing
#print axioms TimeForms.null_word
#print axioms TimeForms.reflected
#print axioms TimeForms.null_pull

end TimeForms
end
