import MassBridge.Upper

/-! Place a whole finite family inside the same physical box. Test support is never assumed to be connected. -/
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

theorem margin_shrink {d : ℝ} (h : Strict tr i μ δ G w) (e : d ≤ δ) :
    Strict tr i μ d G w := by
  refine ⟨h.1,fun p hp x hx ν => (h.2.1 p hp x hx ν).trans
    (sub_le_sub_left e _),fun p hp x hx => e.trans (h.2.2.1 p hp x hx),?_⟩
  exact h.2.2.2.imp fun q x hx y hy => e.trans (q x hx y hy)

theorem upper_family (tr : Trajectory) (a : ∀ j, Upper μ (W j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ j, Strict tr i μ δ Set.univ (W j) := by
  choose d hd h using fun j => (a j).fits tr
  have e : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j, r ≤ d j :=
    eventually_all.mpr fun j => eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (hd j))
  obtain ⟨r,b,c⟩ := (e.and self_mem_nhdsWithin).exists
  refine ⟨r,c,?_⟩
  filter_upwards [eventually_all.mpr h] with i u j
  exact margin_shrink (u j) (b j)

theorem upper_doubled (D : Notes tr) (h : Upper μ u) (g : Upper μ v) :
    Xi.SepA (Xi.tests (doubled D μ u v)) := by
  obtain ⟨d,hd,a⟩ := h.fits tr
  obtain ⟨e,he,b⟩ := g.fits tr
  obtain ⟨i,s,t⟩ := (a.and b).exists
  have h₁ := margin_shrink s (min_le_left d e)
  have h₂ := margin_shrink t (min_le_right d e)
  have z := doubled_separated (D:=D) (lt_min hd he) h₁ h₂
  refine ⟨?_,List.pairwise_map.mpr (z.imp ?_)⟩
  · intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
      apply ((h.support q hq).comp_homeomorph (BoundsSplit.flip μ).toHomeomorph).mono
      intro x hx e
      apply hx
      change star (q.2 (BoundsSplit.flip μ x)) = 0
      change q.2 (BoundsSplit.flip μ x) = 0 at e
      rw [e,star_zero]
    · exact g.support p hp
  · intro x y s
    apply Set.disjoint_left.mpr
    intro p hp hq
    have k := s p hp p hq
    rw [sub_self,norm_zero] at k
    exact not_le_of_gt (lt_min hd he) k

#print axioms MassBridge.margin_shrink
#print axioms MassBridge.upper_family
#print axioms MassBridge.upper_doubled

end MassBridge
end
