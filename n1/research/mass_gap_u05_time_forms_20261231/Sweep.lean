import TimeForms.Bound

/-! Sweeping a compact time interval stays a compact distance away from the diagonals. -/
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

def swept (d : Fin k → ℝ) (f : Fin k → Test) (t : ℝ) (j : Fin k) :=
  shiftT (along (d j * t)) (f j)

def sweep (d : Fin k → ℝ) (p : ℝ × (Fin k → E4)) (j : Fin k) :=
  p.2 j + along (d j * p.1)

def tube (K : Set ℝ) (d : Fin k → ℝ) (f : Fin k → Test) :=
  sweep d '' (K ×ˢ {x | ∀ j, x j ∈ tsupport (f j)})

theorem tube_compact (hK : IsCompact K) (a : ∀ j, HasCompactSupport (f j))
    (d : Fin k → ℝ) : IsCompact (tube K d f) := by
  refine (hK.prod (isCompact_pi_infinite fun j => (a j).isCompact)).image ?_
  unfold sweep along
  fun_prop

theorem shift_back {φ : Test} {x : E4} (y : E4) (a : x ∈ tsupport φ) :
    x + y ∈ tsupport (shiftT y φ) := by
  have h : shiftT (-y) (shiftT y φ) = φ := by
    ext z
    change φ (z - -y - y) = φ z
    rw [sub_neg_eq_add,add_sub_cancel_right]
  have s := shiftT_supp (v := -y) (f := shiftT y φ) (x := x) (by rwa [h])
  rwa [sub_neg_eq_add] at s

theorem ordered_injective (a : TimeOrdered f) {x : Fin k → E4}
    (h : ∀ j, x j ∈ tsupport (f j)) : Injective x := by
  have g : StrictMono (fun j => x j 0) := fun i j e => a.2 i j e _ (h i) _ (h j)
  exact fun _ _ e => g.injective (congrArg (fun p : E4 => p 0) e)

theorem tube_injective (h : ∀ t ∈ K, TimeOrdered (swept d f t)) :
    tube K d f ⊆ {x | Injective x} := by
  rintro _ ⟨⟨t,x⟩,⟨a,b⟩,rfl⟩
  exact ordered_injective (h t a) fun j => shift_back _ (b j)

#print axioms TimeForms.swept
#print axioms TimeForms.sweep
#print axioms TimeForms.tube
#print axioms TimeForms.tube_compact
#print axioms TimeForms.shift_back
#print axioms TimeForms.ordered_injective
#print axioms TimeForms.tube_injective

end TimeForms
end
