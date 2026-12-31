import TimeForms.BoundedFamily

/-! Separate translations of two ordered blocks. -/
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

def travel (t : ℝ) (l : List (ℝ × Mark)) :=
  l.map fun p => shiftM (along (p.1*t)) p.2

theorem travel_bound (a : FieldNodes.PointClauses S P o) (hK : IsCompact K)
    (l : List (ℝ × Mark)) (hc : ∀ p ∈ l, HasCompactSupport p.2.2)
    (h : ∀ t ∈ K, FieldNodes.Ordered (travel t l)) :
    ∃ C : ℝ, ∀ t ∈ K, ‖FieldNodes.val S (travel t l)‖ ≤ C := by
  obtain ⟨k,m,rfl⟩ : ∃ (k : ℕ) (m : Fin k → ℝ × Mark), l = List.ofFn m :=
    ⟨l.length,l.get,(List.ofFn_get l).symm⟩
  let b (t : ℝ) := fun j => shiftM (along ((m j).1*t)) (m j).2
  have he (t : ℝ) : travel t (List.ofFn m) = List.ofFn (b t) := List.map_ofFn _ _
  have f : ∀ j, HasCompactSupport (m j).2.2 :=
    fun j => hc (m j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
  have p : ∀ t ∈ K, TimeOrdered (swept (fun j => (m j).1) (fun j => (m j).2.2) t) := by
    intro t ht
    exact (ofFn_time (b t)).mp (by rw [← he];exact h t ht)
  obtain ⟨C,e⟩ := family_bound a hK f p (fun j => (m j).2.1)
  refine ⟨C,fun t ht => ?_⟩
  rw [he,ofFn_val]
  exact e t ht

theorem blocks_bound (a : FieldNodes.PointClauses S P o) (hK : IsCompact K)
    (hu : FieldNodes.Ordered u) (hv : FieldNodes.Ordered v)
    (h : ∀ t ∈ K, FieldNodes.Ordered (pushed (-t) u ++ pushed t v)) :
    ∃ C : ℝ, ∀ t ∈ K, ‖FieldNodes.val S (pushed (-t) u ++ pushed t v)‖ ≤ C := by
  let l := (u.map (Prod.mk (-1:ℝ))) ++ (v.map (Prod.mk (1:ℝ)))
  have e (t : ℝ) : travel t l = pushed (-t) u ++ pushed t v := by
    simp [travel,l,List.map_map,pushed,stepWord,Function.comp_def]
  have hc : ∀ p ∈ l, HasCompactSupport p.2.2 := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact hu.1 _ hq
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact hv.1 _ hq
  simp_rw [← e] at h ⊢
  exact travel_bound a hK l hc h

#print axioms TimeForms.travel
#print axioms TimeForms.travel_bound
#print axioms TimeForms.blocks_bound

end TimeForms
end
