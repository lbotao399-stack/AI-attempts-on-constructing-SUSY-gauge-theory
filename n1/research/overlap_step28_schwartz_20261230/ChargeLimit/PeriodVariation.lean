import ChargeLimit.DiagonalRuns
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Compactness of readings with local control of oscillation
only on tails. A finite mesh reading can be discontinuous. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign

variable {X : Type} [TopologicalSpace X] {s d : Set X} {F : ℕ → X → ℂ}

def Oscillation (F : ℕ → X → ℂ) (s : Set X) :=
  ∀ x ∈ s, ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝[s] x,
    ∀ᶠ n in atTop, ∀ y ∈ U, dist (F n y) (F n x) < ε

def value (F : ℕ → X → ℂ) (x : X) := limUnder atTop fun n => F n x

namespace Oscillation
variable (h : Oscillation F s)
include h

theorem further {u : ℕ → ℕ} (hu : StrictMono u) : Oscillation (F ∘ u) s := by
  intro x hx ε he
  obtain ⟨U,hU,hf⟩ := h x hx ε he
  exact ⟨U,hU,hu.tendsto_atTop.eventually hf⟩

theorem cauchy (hd : d ⊆ s) (hs : s ⊆ closure d) (hc : ∀ x ∈ d, CauchySeq (fun n => F n x))
    (x : X) (hx : x ∈ s) : CauchySeq (fun n => F n x) := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨U,hU,hf⟩ := h x hx (ε/3) he'
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (hs hx)
  obtain ⟨y,hy,hdy⟩ := (Filter.Eventually.and
    (show ∀ᶠ y in 𝓝[d] x, y ∈ U from nhdsWithin_mono x hd hU)
    eventually_mem_nhdsWithin).exists
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hc y hdy) (ε/3) he'
  obtain ⟨M,hM⟩ := eventually_atTop.mp hf
  refine ⟨max M N,fun m hm n hn => ?_⟩
  have h1 := hM m (le_of_max_le_left hm) y hy
  have h2 := hM n (le_of_max_le_left hn) y hy
  have h3 := hN m (le_of_max_le_right hm) n (le_of_max_le_right hn)
  rw [dist_comm] at h1
  exact (dist_triangle4 _ (F m y) (F n y) _).trans_lt (by linarith)

theorem uniform (hc : ∀ x ∈ s, CauchySeq (fun n => F n x)) :
    ContinuousOn (value F) s ∧ TendstoLocallyUniformlyOn F (value F) atTop s := by
  have hl (x : X) (hx : x ∈ s) : Tendsto (fun n => F n x) atTop (𝓝 (value F x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc x hx))
  have hb {x y : X} (hx : x ∈ s) (hy : y ∈ s) {δ : ℝ}
      (hδ : ∀ᶠ n in atTop, dist (F n y) (F n x) < δ) :
      dist (value F y) (value F x) ≤ δ :=
    le_of_tendsto ((hl y hy).dist (hl x hx)) (hδ.mono fun _ hn => hn.le)
  constructor
  · intro x hx
    refine Metric.continuousWithinAt_iff'.mpr fun ε he => ?_
    obtain ⟨U,hU,hf⟩ := h x hx (ε/2) (by positivity)
    filter_upwards [hU,eventually_mem_nhdsWithin] with y hy hs
    exact (hb hx hs (hf.mono fun _ hn => hn y hy)).trans_lt (half_lt_self he)
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε he x hx => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨U,hU,hf⟩ := h x hx (ε/3) he'
  refine ⟨U ∩ s,inter_mem hU self_mem_nhdsWithin,?_⟩
  filter_upwards [hf,Metric.tendsto_nhds.mp (hl x hx) (ε/3) he'] with n hn ht
  rintro y ⟨hy,hs⟩
  have h1 := hb hx hs (hf.mono fun _ hk => hk y hy)
  have h2 := hn y hy
  rw [dist_comm] at ht h2
  exact (dist_triangle4 _ (value F x) (F n x) _).trans_lt (by linarith)

end Oscillation
end ChargeLimit.Heat.Period
