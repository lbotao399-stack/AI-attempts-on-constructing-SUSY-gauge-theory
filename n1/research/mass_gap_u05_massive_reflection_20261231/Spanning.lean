import MassBridge.Matching

/-! One finite generator combination suffices for a whole direction and all cutoffs, with no uniform estimate on coefficients. -/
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
open XuGap.CommonOS
variable {f g : Fin k → Test}
variable {ρ ε : ℝ} {X : ArrayOf Label} {G : Set Label} {p c : ℕ → ℕ}
variable {H : ℕ → Word → Word → ℂ} {U : Fin l → Word} {a : Fin k → ℂ} {b : Fin l → ℂ}

def rowSpace (H : ℕ → Word → Word → ℂ) (P : Word → Prop) :=
  Submodule.span ℂ (rowPair H '' {w | P w})

theorem represent {P : Word → Prop} {x : ProbePair} (h : x ∈ rowSpace H P) :
    ∃ (l : ℕ) (U : Fin l → Word) (b : Fin l → ℂ), (∀ j, P (U j)) ∧ x = combination H U b := by
  classical
  obtain ⟨f,t,ht,_,e⟩ := Submodule.mem_span_iff_exists_finset_subset.mp h
  have q : ∀ z : t, ∃ w, P w ∧ rowPair H w = z.val := fun z => ht z.property
  choose w a b using q
  let d := Fintype.equivFin t
  refine ⟨_,fun j => w (d.symm j),fun j => f (d.symm j).val,fun j => a _,?_⟩
  unfold combination
  rw [← e,← Finset.sum_attach]
  apply Fintype.sum_equiv d
  intro z
  dsimp only
  rw [Equiv.symm_apply_apply,b]

theorem reduce_family {P : Word → Prop} (h : ∀ j, rowPair H (W j) ∈ rowSpace H P)
    (a : Fin k → ℂ) :
    ∃ (l : ℕ) (U : Fin l → Word) (b : Fin l → ℂ), (∀ j, P (U j)) ∧
      ∀ N, quadratic a (fun x y => H N (W x) (W y)) =
        quadratic b (fun x y => H N (U x) (U y)) := by
  have t : combination H W a ∈ rowSpace H P :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)
  obtain ⟨l,U,b,u,e⟩ := represent t
  exact ⟨l,U,b,u,match_quadratic e⟩

#print axioms MassBridge.rowSpace
#print axioms MassBridge.represent
#print axioms MassBridge.reduce_family

end MassBridge
end
