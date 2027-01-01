import TargetFree.Comparison

/-! The short-distance parameter is outside both volume limits. Each error estimate may choose its own two cofinal sets. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

def tends (a : ℕ → ℕ × ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∃ᶠ i in atTop, ∃ᶠ n in atTop, ‖a q (i,n) - z‖ ≤ ε

theorem tends_iff {a : ℕ → ℕ × ℕ → ℂ} {L : ℕ → ℂ} {z : ℂ}
    (t : ∀ q, Tendsto (a q) stages (𝓝 (L q))) :
    tends a z ↔ Tendsto L atTop (𝓝 z) := by
  haveI := stages_neBot
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε e
    filter_upwards [h (ε/2) (half_pos e)] with q hq
    rw [dist_eq_norm]
    have l := ((t q).sub_const z).norm
    exact lt_of_le_of_lt (le_of_tendsto_of_frequently l
      ((frequently_curry_iff _).mpr hq)) (half_lt_self e)
  · intro h ε e
    filter_upwards [h ε e] with q hq
    rw [dist_eq_norm] at hq
    exact (frequently_curry_iff _).mp
      ((((t q).sub_const z).norm.eventually (ge_mem_nhds hq)).frequently)

def readAt (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (φ ψ : ℕ → ℕ) (w : Word Bare)
    (t : ℕ × ℕ) : ℂ :=
  bareValue (p (ψ t.1)) (β (ψ t.1) (φ t.2)) c (N (ψ t.1) (φ t.2))
    (mix (ψ t.1) (φ t.2)) w

theorem readAt_limit (h : IsBare X mix ι) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {w : Word Bare} (hw : Disjoined w) :
    Tendsto (readAt p N c β mix φ ψ w) stages (𝓝 (W (relabel ι w))) := by
  have r : readAt p N c β mix φ ψ w =
      fun t => X.value c β (ψ t.1) (φ t.2) (relabel ι w) :=
    funext fun _ => bare_value h _ _ _
  rw [r]
  exact ordered_value hp hS hW (relabel_ok ι hw)

theorem word_limit (h : IsBare X mix ι) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {w : ℕ → Word Bare} (hw : ∀ q, Disjoined (w q)) (z : ℂ) :
    tends (fun q => readAt p N c β mix φ ψ (w q)) z ↔
      Tendsto (fun q => W (relabel ι (w q))) atTop (𝓝 z) :=
  tends_iff fun q => readAt_limit h hp hS hW (hw q)

end
end TargetFree

#print axioms TargetFree.tends
#print axioms TargetFree.tends_iff
#print axioms TargetFree.readAt
#print axioms TargetFree.readAt_limit
#print axioms TargetFree.word_limit
