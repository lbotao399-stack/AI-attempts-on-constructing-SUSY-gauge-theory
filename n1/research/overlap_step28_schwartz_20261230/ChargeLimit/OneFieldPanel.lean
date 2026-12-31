import ChargeLimit.OneFieldRational
import ChargeLimit.ScreenPanel
import ChargeLimit.DecodedLaw

/-! Finite coefficient searches on finite sums of signed lattice correlations. At fixed accuracy the finite search set is fixed, though its winning triple may change at every stage. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Coordinates (Stage nested)
open Reconstruction (Sampled decoded sampled_iff Patch)
open Screen (panel clip)
variable {A : ∀ k, Patch k} {L : Regulators}

def Search (B : TestFamily) (A : ∀ k, Patch k) (L : Regulators) : Prop :=
  ∀ (a : Small B) (k : ℕ), ∃ Q : Finset RationalFit,
    ∃ᶠ s in nested, ∃ q ∈ Q, ∀ c ∈ a.val,
      ‖atFit (panel A L s) c (rationalFit q)‖ < 1/((k:ℝ)+1)

lemma panel_limit (h : Sampled A L) :
    Screen.Wordwise nested (panel A L) (clip L.table.moment) := by
  obtain ⟨hc,he⟩ := (sampled_iff _).mp h
  intro b
  by_cases hb : Screen.allows b.length
  · simp only [Screen.panel,clip,if_pos hb]
    exact Intrinsic.finite_limit (Screen.accessible_word b (A b.length)) hc he
  simp only [Screen.panel,clip,if_neg hb]
  exact tendsto_const_nhds

theorem search_iff (B : TestFamily) (h : Sampled A L) :
    Search B A L ↔ Approx B (clip L.table.moment) := by
  have hm := panel_limit h
  constructor
  · intro ha a k
    obtain ⟨Q,hQ⟩ := ha a (2*k+1)
    let ε := 1/(((2*k+1:ℕ):ℝ)+1)
    have hp : 0 < ε := by unfold ε; positivity
    have ht : ∀ᶠ s in nested, ∀ q ∈ Q, ∀ c ∈ a.val,
        dist (atFit (panel A L s) c (rationalFit q))
          (atFit (clip L.table.moment) c (rationalFit q)) < ε := by
      refine (eventually_all_finset _).mpr fun q _ => (eventually_all_finset _).mpr fun c _ => ?_
      exact Metric.tendsto_nhds.mp (moving hm tendsto_const_nhds c) ε hp
    obtain ⟨s,⟨q,hq,hs⟩,he⟩ := (hQ.and_eventually ht).exists
    refine ⟨q,fun c hc => ?_⟩
    have hu : ε + ε = 1/((k:ℝ)+1) := by
      unfold ε
      push_cast
      field_simp
      ring
    have hh := hs c hc
    rw [← dist_zero_left] at hh
    rw [← hu,← dist_zero_left]
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hh (he q hq c hc))
  intro ha a k
  obtain ⟨q,hq⟩ := ha a k
  refine ⟨{q},Eventually.frequently ?_⟩
  have ht : ∀ᶠ s in nested, ∀ c ∈ a.val,
      ‖atFit (panel A L s) c (rationalFit q)‖ < 1/((k:ℝ)+1) :=
    (eventually_all_finset _).mpr fun c hc =>
      (moving hm tendsto_const_nhds c).norm.eventually (gt_mem_nhds (hq c hc))
  exact ht.mono fun _ hu => ⟨q,Finset.mem_singleton_self _,hu⟩

end ChargeLimit.OneField
