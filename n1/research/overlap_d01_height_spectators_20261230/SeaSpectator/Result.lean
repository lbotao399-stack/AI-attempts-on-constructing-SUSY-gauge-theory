import SeaSpectator.Criterion

/-! Transfer to the original path families. The local price and transport budgets are the ones used before any spectator is applied. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
    {ι κ : Type*} {T : Roster s.reference.geometry.n ι κ} {W : ℝ}
    {B r : ι → ℕ} {P : ι → ℝ}
variable {f w : Family s} {A p E d H : ℝ} {L : ℕ}

variable {δ : Type*} {tag : ι → δ} {J : Finset δ} {D Q Z : ℝ}

include hs in
theorem paths_with_spectator (h : Collection s T B r P W)
    (ht : distinct tag J T) (hQ : 0 ≤ Q)
    (hb : ∀ i ∈ T.roots, prefactor (B i) (r i) (P i) d ≤ Q)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (hD : 0 ≤ D) (hf : Controlled s f (Z * Real.sqrt s.reference.spacing))
    (hp : -(physical s f f).re ≤ D * s.reference.spacing)
    (hw : Controlled s w H) (hH : 0 ≤ H)
    (q : Spectator s) (hq : Measurable q) {M : ℝ} (hM : 0 ≤ M) (hm : boundedOn s M q) :
    Integrable (observed s (assembled T + f) w q) (links s) ∧
    ‖value s (assembled T + f) w q‖ ≤
      M * (H * Real.sqrt ((Real.sqrt (W * (J.card * Q)) + Real.sqrt D)^2 *
        rate s.reference.spacing / s.mass)) := by
  obtain ⟨hc,hp'⟩ := paths_with_local hs h ht hQ hb h₁ hd hD hf hp
  exact ⟨observed_integrable hs hc hw hq hm,
    (value_bound hs hc hw hm).trans
      (mul_le_mul_of_nonneg_left (two_bound hs hc hw hH hp') hM)⟩

include hs in
theorem paths_dual (h : Collection s T B r P W)
    (ht : distinct tag J T) (hQ : 0 ≤ Q)
    (hb : ∀ i ∈ T.roots, prefactor (B i) (r i) (P i) d ≤ Q)
    (h₁ : s.reference.spacing ≤ 1) (hd : (s.reference.geometry.n:ℝ)*s.reference.spacing ≤ d)
    (hD : 0 ≤ D) (hf : Controlled s f (Z * Real.sqrt s.reference.spacing))
    (hp : -(physical s f f).re ≤ D * s.reference.spacing)
    (hw : Controlled s w H) :
    IsGreatest (rangeOf s (assembled T + f) w) (readTV s (assembled T + f) w) ∧
    s.mass * readTV s (assembled T + f) w ^ 2 ≤
      (Real.sqrt (W * (J.card * Q)) + Real.sqrt D)^2 *
        rate s.reference.spacing * second s w := by
  obtain ⟨hc,hp'⟩ := paths_with_local hs h ht hQ hb h₁ hd hD hf hp
  have hnn : 0 ≤ second s w := by
    unfold second bracket
    exact div_nonneg (integral_nonneg (fun U =>
      mul_nonneg (sea_nonneg s hs U) (sq_nonneg _))) (stage_positive s hs).le
  exact ⟨greatest hs hc hw,
    (two_slots hs hc hw).trans
      (mul_le_mul_of_nonneg_right hp' hnn)⟩

#print axioms XuGap.SeaSpectator.paths_with_spectator
#print axioms XuGap.SeaSpectator.paths_dual

end XuGap.SeaSpectator
