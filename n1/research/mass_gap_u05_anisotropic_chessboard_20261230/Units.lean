import StripBound.Single

/-! Derivative bounds and the labels of a reflected copy. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B : ℝ}
def BoundedTests (r : ℕ) (B : ℝ) (w : Word) :=
  ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B

theorem BoundedTests.nil (r : ℕ) (B : ℝ) : BoundedTests r B [] :=
  fun _ h => (List.not_mem_nil h).elim

theorem BoundedTests.join (h : BoundedTests r B u) (k : BoundedTests r B v) :
    BoundedTests r B (u ++ v) := by
  intro p hp
  exact (List.mem_append.1 hp).elim (h p) (k p)

theorem BoundedTests.slide_by (g : BoundedTests r B w) (μ : Fin 4) (t : ℝ) :
    BoundedTests r B (slide μ t w) := by
  intro p hp j hj
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
  exact (shiftT_norm _ _ _).trans (g q hq _ hj)

theorem BoundedTests.reflect (g : BoundedTests r B w)
    (θ : Fin 4 → Label → Label) (μ : Fin 4) : BoundedTests r B (reflW θ μ w) := by
  intro p hp j hj
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  exact (reflT_norm _ _ _).trans (g q hq _ hj)

theorem BoundedTests.orient (g : BoundedTests r B w)
    (θ : Fin 4 → Label → Label) (μ : Fin 4) (ℓ : ℝ) (s : Bool) :
    BoundedTests r B (orient θ μ ℓ w s) := by
  unfold StripBound.orient
  split
  · exact (g.reflect θ μ).slide_by μ ℓ
  · exact g

theorem BoundedTests.place (g : ∀ j ∈ x, BoundedTests r B (f j)) (μ : Fin 4) (ℓ t : ℝ) :
    BoundedTests r B (StripBound.place μ ℓ f t x) := by
  induction x generalizing t with
  | nil => exact BoundedTests.nil _ _
  | cons a u ih =>
    exact ((g a List.mem_cons_self).slide_by μ t).join
      (ih (fun j hj => g j (List.mem_cons_of_mem _ hj)) (t+ℓ))

theorem orient_length (θ : Fin 4 → Label → Label) (μ : Fin 4) (ℓ : ℝ)
    (w : Word) (s : Bool) : (orient θ μ ℓ w s).length = w.length := by
  cases s <;> simp [orient,reflected,slide,reflW]

theorem placed_length {k : ℕ} (h : ∀ j ∈ x, (f j).length = k) (μ : Fin 4) (ℓ t : ℝ) :
    (place μ ℓ f t x).length = k * x.length := by
  induction x generalizing t with
  | nil => simp [place]
  | cons a x ih =>
    rw [place,List.length_append,slide,List.length_map,h a List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),List.length_cons,Nat.mul_succ,add_comm]

theorem Band.orient (g : Band ν a b w) (hn : ν ≠ μ)
    (θ : Fin 4 → Label → Label) (ℓ : ℝ) (s : Bool) :
    Band ν a b (StripBound.orient θ μ ℓ w s) := by
  unfold StripBound.orient
  split
  · exact (g.flip_other hn θ).slide_other hn ℓ
  · exact g

#print axioms StripBound.BoundedTests
#print axioms StripBound.BoundedTests.nil
#print axioms StripBound.BoundedTests.join
#print axioms StripBound.BoundedTests.slide_by
#print axioms StripBound.BoundedTests.reflect
#print axioms StripBound.BoundedTests.orient
#print axioms StripBound.BoundedTests.place
#print axioms StripBound.orient_length
#print axioms StripBound.placed_length
#print axioms StripBound.Band.orient

end StripBound
end
