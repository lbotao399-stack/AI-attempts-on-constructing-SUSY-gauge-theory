import OriginalFields.Segments
import OriginalFields.Selections

/-! Move the last diagonal entry across the seam at finite cutoff. -/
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

theorem ordinary_endpoint (g : Grid D) {q J : ℕ} {r : ℝ} (ar : radius w M) (hp : 0 < M)
    (hr : 0 ≤ r) (hu : r ≤ D.a₀) (hq : M + D.a₀ + 1 ≤ q * D.a₀)
    (hl : tr.side i / 2 = ((J:ℝ)+q)*D.a₀) (hm : M + q*D.a₀ < tr.side i / 2)
    (hs : fits tr N D.a₀) :
    Xi.corrA D.R i N (front D w (tick D.a₀ r J)) =
    Xi.corrA D.R i N (back D w (q*D.a₀-r)) := by
  have l : tr.side i / 2 = ((J+q:ℕ):ℝ)*D.a₀ := by push_cast;exact hl
  have f : fits tr N (tr.side i / 2) := l.symm ▸ fits_nat hs (J+q)
  have x : tick D.a₀ r J - tr.side i / 2 = r-q*D.a₀ := by rw [hl,tick]; ring
  have y : tr.side i / 2 - tick D.a₀ r J = q*D.a₀-r := by linarith
  have b : box tr i (pushed (tick D.a₀ r J) w) := by
    apply box_radius ar
    have hd := g.pos
    rw [tick,abs_of_nonneg (by positivity)]
    linarith
  have a : box tr i (pushed (tick D.a₀ r J - tr.side i / 2) w) := by
    apply box_radius ar
    have hd := g.pos
    rw [x,abs_of_nonpos (by linarith)]
    linarith
  have t := swap_end D (i := i) rfl f b a
  rwa [y] at t

def plainUnder (D : Notes tr) (w u v : Word) : Prop :=
  ∀ᶠ i in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    (Xi.corrA D.R i N w).re ≤
    max (Xi.corrA D.R i N u).re (Xi.corrA D.R i N v).re + ε

theorem ReadsPlain.under (r : ReadsPlain D S) (a : FieldNodes.Ordered w)
    (b : FieldNodes.Ordered u) (e : FieldNodes.Ordered v) (h : plainUnder D w u v) :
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

#print axioms OriginalFields.ordinary_endpoint
#print axioms OriginalFields.plainUnder
#print axioms OriginalFields.ReadsPlain.under

end OriginalFields
end
