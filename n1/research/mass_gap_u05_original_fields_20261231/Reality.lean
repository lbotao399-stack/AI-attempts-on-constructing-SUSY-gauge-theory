import OriginalFields.Selections
import OriginalFields.Exchange

/-! Shift above the plane to identify the adjoint, then shift back. -/
noncomputable section
namespace OriginalFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

theorem ReadsPlain.eq (r : ReadsPlain D S) (a : FieldNodes.Ordered u) (b : FieldNodes.Ordered v)
    (e : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      Xi.corrA D.R i N u = Xi.corrA D.R i N v) :
    FieldNodes.val S u = FieldNodes.val S v := by
  obtain ⟨p,c,B,hp,hc,w⟩ := r
  obtain ⟨f,g⟩ := w u a
  obtain ⟨f',g'⟩ := w v b
  refine tendsto_nhds_unique_of_eventuallyEq g g' ?_
  filter_upwards [f,f',hp.tendsto_atTop.eventually e] with i h k t
  exact tendsto_nhds_unique_of_eventuallyEq h k (hc.tendsto_atTop.eventually t)

theorem ReadsPlain.move (r : ReadsPlain D S) (a : FieldNodes.Ordered w)
    (t : ℝ) (h : ∀ᶠ N in atTop, fits tr N t) :
    FieldNodes.val S (pushed t w) = FieldNodes.val S w := by
  apply r.eq (pushed_ordered t a) a
  filter_upwards [fixed_box tr a,fixed_box tr (pushed_ordered t a)] with i f g
  exact h.mono fun _ e => move_ordinary D.R e f g

theorem ReadsPlain.adjoint (r : ReadsPlain D S) (h : FiniteTail D) (a : FieldNodes.Positive w) :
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

theorem ReadsPlain.real (r : ReadsPlain D S) (h : FiniteTail D) (g : Grid D) (e : Agrees o D) :
    Reality S o := by
  intro u v a f
  obtain ⟨j,b⟩ := early_push g a
  have t := (grid_fits g).mono fun _ t => fits_nat t j
  have m := t.mono fun _ t => fits_neg t
  have y := r.adjoint h b
  rw [pushed_reflect,r.move a _ t,r.move (reflect_ordered D a) _ m] at y
  rw [time_reflected e f,y]

theorem ReadsPlain.form (r : ReadsPlain D S) (h : FiniteTail D) (e : Agrees o D)
    (a : Fin k → ℂ) (F F' : Fin k → FieldNodes.Wd)
    (b : ∀ j, FieldNodes.Positive (F j)) (f : ∀ j, FieldNodes.Reflected o (F j) (F' j)) :
    ∃ z : ℝ, 0 ≤ z ∧ FieldNodes.form S a a F' F = (z:ℂ) := by
  have x : F' = fun j => reflW D.θ 0 (F j) := funext fun j => time_reflected e (f j)
  rw [x]
  exact r.gram h b a

#print axioms OriginalFields.ReadsPlain.eq
#print axioms OriginalFields.ReadsPlain.move
#print axioms OriginalFields.ReadsPlain.adjoint
#print axioms OriginalFields.ReadsPlain.real
#print axioms OriginalFields.ReadsPlain.form

end OriginalFields
end
