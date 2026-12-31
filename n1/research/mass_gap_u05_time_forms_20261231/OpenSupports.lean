import TimeForms.TimeRoom

/-! Time ordering persists for all tests in one product of enlarged support spaces. -/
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

theorem ordered_space (h : TimeOrdered f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, (∀ j, g j ∈ supportSpace f δ j) → TimeOrdered g := by
  have e : ∀ᶠ d : ℝ in 𝓝 0, ∀ i j, i < j →
      ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x 0 + d < y 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases q : i < j
    · exact (room_pair (h.1 i) (h.1 j) (h.2 i j q)).mono fun _ v _ => v
    exact Eventually.of_forall fun _ v => (q v).elim
  obtain ⟨d,u,g⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hd : 0 < d := g
  refine ⟨d,hd,?_⟩
  intro m hm
  have hc := fun j => region_compact (h.1 j) (d/4)
  have hs (j : Fin k) : tsupport (m j) ⊆ region (f j) (d/4) :=
    (supp_iff (hc j).isClosed _).mp (hm j)
  exact ⟨fun j => (hc j).of_isClosed_subset (isClosed_tsupport _) (hs j),
    fun i j l x hx y hy => enlarge_pair hd (u i j l) x (hs i hx) y (hs j hy)⟩

theorem shift_ordered (h : TimeOrdered f) (v : E4) : TimeOrdered fun j => shiftT v (f j) := by
  refine ⟨fun j => shift_compact (h.1 j) v,?_⟩
  intro i j e x hx y hy
  exact (sub_lt_sub_iff_right _).mp (h.2 i j e _ (shiftT_supp hx) _ (shiftT_supp hy))

#print axioms TimeForms.ordered_space
#print axioms TimeForms.shift_ordered

end TimeForms
end
