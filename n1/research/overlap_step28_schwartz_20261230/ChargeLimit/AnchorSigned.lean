import ChargeLimit.AnchorDecision
import ChargeLimit.AnchorRecovery

/-! Signed-lattice consistency of every fitting rule on the three selected entries. The convergence statement uses the original nested limit and does not extract a subsequence. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Reconstruction (Patch)
open Coordinates (Stage nested)
open Tubes
variable {B : TestFamily} {L : Regulators} {m : Word → ℂ}
  {A : ∀ k, Patch k} {g : Test} {z y w : ℂ} {p : Port B}

theorem clipped_bound (hl : LocalMoments m) (hs : p.Signal (Screen.clip m))
    (hu : p.Solves (Screen.clip m) u) : ∃ C, p.Bound (Screen.clip m) u C := by
  have hm := Screen.clip_eq m
  obtain ⟨C,h⟩ := p.stability hl ((p.signal_congr hm).mp hs) ((p.solves_congr hm).mp hu)
  exact ⟨C,by simpa only [Port.Bound,atFit,read_congr hm] using h⟩

theorem bound_of_law (h : WardLimit B L z y w)
    (hp : p.Signal (Screen.clip L.table.moment)) :
    ∃ C, p.Bound (Screen.clip L.table.moment) ![z,y,w] C := by
  obtain ⟨hb,ht⟩ := (ward_table B).mp h
  have hl : LocalMoments L.table.moment := ⟨hb.tests.1.fields,hb.tests.1.invariant⟩
  exact clipped_bound hl hp (probes_zero ((finite_iff hl B).mpr ht) p)

theorem signed (h : WardLimit B L z y w) (hp : p.Signal (Screen.clip L.table.moment))
    (A : ∀ k, Patch k) (X : Stage → Fit)
    (hx : ∀ j, Tendsto (fun i => atFit (Screen.panel A L i) (p.probe j) (X i)) nested (𝓝 0)) :
    (∀ᶠ i in nested, X i 2 ≠ 0) ∧ Tendsto (Ordered.normalize ∘ X) nested
      (𝓝 ![Ordered.phase w * z,Ordered.phase w * y,(‖w‖:ℂ)]) := by
  obtain ⟨C,hc⟩ := bound_of_law h hp
  obtain ⟨hb,ht⟩ := (ward_table B).mp h
  have he : Ordered.normalize ![z,y,w] = ![Ordered.phase w * z,Ordered.phase w * y,(‖w‖:ℂ)] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    exact Ordered.phase_mul ht.nonzero
  rw [← he]
  exact p.recovery (u:=![z,y,w]) ht.nonzero hc (Screen.panel_limit A hb) hx

theorem stable_measurements (h : WardLimit B L z y w)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    ∃ (p : Port B) (C : ℝ), p.Signal (Screen.clip L.table.moment) ∧
      p.Bound (Screen.clip L.table.moment) ![z,y,w] C ∧
      ∀ (A : ∀ k, Patch k) (X : Stage → Fit),
        (∀ j, Tendsto (fun i => atFit (Screen.panel A L i) (p.probe j) (X i)) nested (𝓝 0)) →
        (∀ᶠ i in nested, X i 2 ≠ 0) ∧ Tendsto (Ordered.normalize ∘ X) nested
          (𝓝 ![Ordered.phase w * z,Ordered.phase w * y,(‖w‖:ℂ)]) := by
  obtain ⟨p,hp⟩ := law_signal h hg hi he
  obtain ⟨C,hc⟩ := bound_of_law h hp
  exact ⟨p,C,hp,hc,signed h hp⟩

end ChargeLimit.Stability
