import TimeForms.Sweep

/-! A common compact set controls all smeared integrals in a compact family. -/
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

def entry (P : FieldNodes.Points) (A : Fin k → Label) (f : Fin k → Test) (x : Fin k → E4) :=
  P k x A * ∏ j, f j (x j)

theorem tube_zero (P : FieldNodes.Points) (A : Fin k → Label) (ht : t ∈ K)
    (x : Fin k → E4) (hx : x ∉ tube K d f) : entry P A (swept d f t) x = 0 := by
  by_contra h
  have q := right_ne_zero_of_mul h
  have e : ∀ j, x j - along (d j * t) ∈ tsupport (f j) := by
    intro j
    exact shiftT_supp (subset_tsupport (swept d f t j)
      ((Finset.prod_ne_zero_iff.mp q) j (Finset.mem_univ j)))
  apply hx
  refine ⟨(t,fun j => x j - along (d j * t)),⟨ht,e⟩,?_⟩
  funext j
  exact sub_add_cancel _ _

theorem entry_cont (a : FieldNodes.PointClauses S P o)
    (h : ∀ t ∈ K, TimeOrdered (swept d f t)) (A : Fin k → Label) :
    ContinuousOn (fun p : ℝ × (Fin k → E4) => entry P A (swept d f p.1) p.2)
      (K ×ˢ tube K d f) := by
  refine ContinuousOn.mul ((a.smooth k A).continuousOn.comp continuous_snd.continuousOn
    (fun _ hx => tube_injective h hx.2)) ?_
  apply Continuous.continuousOn
  refine continuous_finset_prod _ ?_
  intro j _
  exact (f j).continuous.comp (show Continuous (fun p : ℝ × (Fin k → E4) =>
    p.2 j - along (d j * p.1)) from by unfold along;fun_prop)

#print axioms TimeForms.entry
#print axioms TimeForms.tube_zero
#print axioms TimeForms.entry_cont

end TimeForms
end
