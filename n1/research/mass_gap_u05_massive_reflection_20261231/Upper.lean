import MassBridge.WholePeriod

/-! Compact separated supports strictly above an arbitrary coordinate plane have a positive margin. This includes the empty word. -/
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

def Upper (μ : Fin 4) (w : Word) : Prop :=
  Xi.SepA (Xi.tests w) ∧ ∀ p ∈ w, ∀ x ∈ tsupport p.2, 0 < x μ

theorem Upper.support (h : Upper μ w) (p : Mark) (e : p ∈ w) :
    HasCompactSupport p.2 :=
  h.1.1 p.2 (List.mem_map_of_mem e)

theorem Upper.margin (h : Upper μ w) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ w, ∀ x ∈ tsupport p.2, d ≤ x μ := by
  induction w with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons p w ih =>
    have t : Upper μ w :=
      ⟨sepA_sublist (List.sublist_cons_of_sublist p (List.Sublist.refl w)) h.1,
        fun q e => h.2 q (List.mem_cons_of_mem p e)⟩
    obtain ⟨d,a,b⟩ := ih t
    have k : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ tsupport p.2, e ≤ x μ := by
      rcases (tsupport p.2).eq_empty_or_nonempty with q|q
      · exact ⟨1,one_pos,by simp [q]⟩
      obtain ⟨m,u,v⟩ := (h.support p (by simp)).exists_isMinOn q
        (f := fun x : E4 => x μ) (by fun_prop)
      exact ⟨m μ,h.2 p (by simp) m u,fun _ e => v e⟩
    obtain ⟨e,q,r⟩ := k
    refine ⟨min d e,lt_min a q,fun z hz x hx => ?_⟩
    rcases List.mem_cons.mp hz with rfl|m
    · exact (min_le_right _ _).trans (r x hx)
    exact (min_le_left _ _).trans (b z m x hx)

theorem Upper.fits (tr : Trajectory) (h : Upper μ w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, Strict tr i μ δ Set.univ w := by
  obtain ⟨d,a,b⟩ := h.margin
  obtain ⟨δ,hδ,e,q,r⟩ := sepA_inside tr h.1 d a
  exact ⟨δ,hδ,r.mono fun _ z =>
    ⟨fun _ _ => Set.mem_univ _,z,fun p hp x hx => e.trans (b p hp x hx),q⟩⟩

#print axioms MassBridge.Upper
#print axioms MassBridge.Upper.support
#print axioms MassBridge.Upper.margin
#print axioms MassBridge.Upper.fits

end MassBridge
end
