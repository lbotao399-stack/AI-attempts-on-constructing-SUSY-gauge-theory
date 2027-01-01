import TimeForms.Readings

/-! Fixed shifts on the coarse grid descend to every selected time functional. -/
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

theorem Reads.eq (r : Reads D S) (a : FieldNodes.Ordered u) (b : FieldNodes.Ordered v)
    (e : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      corrAO (restore D) i N u = corrAO (restore D) i N v) :
    FieldNodes.val S u = FieldNodes.val S v := by
  obtain ⟨p,c,B,hp,hc,w⟩ := r
  obtain ⟨f,g⟩ := w u a
  obtain ⟨f',g'⟩ := w v b
  refine tendsto_nhds_unique_of_eventuallyEq g g' ?_
  filter_upwards [f,f',hp.tendsto_atTop.eventually e] with i h k t
  exact tendsto_nhds_unique_of_eventuallyEq h k (hc.tendsto_atTop.eventually t)

theorem Reads.move (r : Reads D S) (a : FieldNodes.Ordered w)
    (t : ℝ) (h : ∀ᶠ N in atTop, fits tr N t) :
    FieldNodes.val S (pushed t w) = FieldNodes.val S w := by
  apply r.eq (pushed_ordered t a) a
  filter_upwards [fixed_box tr a,fixed_box tr (pushed_ordered t a)] with i f g
  exact h.mono fun _ e => move_corr (restore D) e f g

theorem Reads.adjoint (r : Reads D S) (h : FaceInputs D) (a : FieldNodes.Positive w) :
    FieldNodes.val S (reflW D.θ 0 w) = star (FieldNodes.val S w) := by
  have t : ∀ j, FieldNodes.Positive (![[],w] j) := by
    intro j
    fin_cases j
    · change FieldNodes.Positive []
      simp [FieldNodes.Positive,FieldNodes.Ordered]
    exact a
  have z := gram_hermitian (r.gram h t) 1 0
  change star (FieldNodes.val S (reflW D.θ 0 [] ++ w)) =
    FieldNodes.val S (reflW D.θ 0 w ++ []) at z
  simpa [reflW] using z.symm

#print axioms TimeForms.Reads.eq
#print axioms TimeForms.Reads.move
#print axioms TimeForms.Reads.adjoint

end TimeForms
end
