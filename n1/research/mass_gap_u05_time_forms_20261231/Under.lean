import TimeForms.Cut

/-! An endpoint bound with errors removed at fixed period, before the outer limit. -/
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

def under (D : Notes tr) (w u v : Word) : Prop :=
  ∀ᶠ i in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    (corrAO (restore D) i N w).re ≤
    max (corrAO (restore D) i N u).re (corrAO (restore D) i N v).re + ε

theorem tendsto_re {f : ℕ → ℂ} {x : ℂ} (e : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun i => (f i).re) atTop (𝓝 x.re) :=
  (Complex.continuous_re.tendsto _).comp e

theorem Reads.under (r : Reads D S) (a : FieldNodes.Ordered w)
    (b : FieldNodes.Ordered u) (e : FieldNodes.Ordered v) (h : under D w u v) :
    (FieldNodes.val S w).re ≤ max (FieldNodes.val S u).re (FieldNodes.val S v).re := by
  obtain ⟨p,c,B,hp,hc,t⟩ := r
  obtain ⟨f,g⟩ := t w a
  obtain ⟨f',g'⟩ := t u b
  obtain ⟨f'',g''⟩ := t v e
  refine le_of_tendsto_of_tendsto (tendsto_re g) ((tendsto_re g').max (tendsto_re g'')) ?_
  filter_upwards [hp.tendsto_atTop.eventually h,f,f',f''] with i d x y z
  apply le_of_forall_pos_le_add
  intro ε hε
  exact le_of_tendsto_of_tendsto (tendsto_re x) (((tendsto_re y).max (tendsto_re z)).add_const ε)
    (hc.tendsto_atTop.eventually (d ε hε))

theorem error_scale (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η * (J:ℝ)^2 ≤ ε := by
  refine ⟨ε / ((J:ℝ)^2+1),by positivity,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

#print axioms TimeForms.under
#print axioms TimeForms.tendsto_re
#print axioms TimeForms.Reads.under
#print axioms TimeForms.error_scale

end TimeForms
end
