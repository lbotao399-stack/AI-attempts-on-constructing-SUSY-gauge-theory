import SeaWidths.Tags
import SeaWidths.Original

/-! The measured path bound with one physical local term, repeated widths and arbitrary bounded Borel events. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {ι κ : Type*} {T : Roster s.reference.geometry.n ι κ} {W : ℝ}
    {B r : ι → ℕ} {P : ι → ℝ}
variable {f w : Family s} {A p E d H : ℝ} {L : ℕ}

variable {δ : Type*} {tag : ι → δ} {J : Finset δ} {D Q Z : ℝ}

include hs in
theorem paths_with_local (h : Collection s T B r P W)
    (ht : distinct tag J T) (hQ : 0 ≤ Q)
    (hb : ∀ i ∈ T.roots, prefactor (B i) (r i) (P i) d ≤ Q)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (hD : 0 ≤ D) (hf : Controlled s f (Z * Real.sqrt s.reference.spacing))
    (hp : -(physical s f f).re ≤ D * s.reference.spacing) :
    Controlled s (assembled T + f)
      ((Real.sqrt (J.card * W) + Z) * Real.sqrt s.reference.spacing) ∧
    budget s (assembled T + f) ≤
      (Real.sqrt (W * (J.card * Q)) + Real.sqrt D)^2 * rate s.reference.spacing := by
  rw [actual hs hf] at hp
  exact ordinary hs h (disjoint_budget tag J ht) hD (by positivity)
    hf hp h₁ hd (tag_charge tag J ht hQ hb)

include hs in
theorem absolute_event (h : Collection s T B r P W)
    (ht : distinct tag J T) (hQ : 0 ≤ Q)
    (hb : ∀ i ∈ T.roots, prefactor (B i) (r i) (P i) d ≤ Q)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (hD : 0 ≤ D) (hf : Controlled s f (Z * Real.sqrt s.reference.spacing))
    (hp : -(physical s f f).re ≤ D * s.reference.spacing)
    (hw : Controlled s w H) (hH : 0 ≤ H)
    {θ : Field s → ℝ} (hθ : Measurable θ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ U, Active s.reference.beta U s.mass → |θ U| ≤ M) :
    |watched s (assembled T + f) w θ| ≤
      M * (H * Real.sqrt ((Real.sqrt (W * (J.card * Q)) + Real.sqrt D)^2 *
        rate s.reference.spacing / s.mass)) := by
  obtain ⟨hc,hp'⟩ := paths_with_local hs h ht hQ hb h₁ hd hD hf hp
  exact (event_integral hs hc hw hθ hm).2.trans
    (mul_le_mul_of_nonneg_left (two_bound hs hc hw hH hp') hM)

#print axioms XuGap.SeaWidths.paths_with_local
#print axioms XuGap.SeaWidths.absolute_event

end XuGap.SeaWidths
