import ChargeLimit.BridgeRealization
import ChargeLimit.WordTests
import ChargeLimit.CoreRotation

/-! Complete the signed construction with single-current
checks at a positive Euclidean gap. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Bridge
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
variable {l : Word} {o : Bool} {i : Fin 2} {n : ℕ}
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
variable {C : Carrier G} {V : Evolution C S} {A : Rows V.flow} {Ω : UnitEnd V.flow}

open Reconstruction Coordinates
variable {L : Regulators} {B : TestFamily}

theorem local_moments (ha : Reflected A) (hn : shrink L = L)
    (hr : Charts A Ω) (h : ChosenProducts L A Ω.ends) :
    LocalMoments (A.data Ω.ends).moment := by
  have hp := (chosen_products_iff Ω.strong).mp h
  obtain ⟨hc,hw⟩ := all_products_iff.mp hp
  obtain ⟨P⟩ := patches_exist
  have ht := (hw.checks hc ha (hp.charts_iff.mp hr) P).1
  have hm := ((euclidean_local_iff hn).mp ht).2
  rwa [ht.sampled.decoded_eq,hw.moments hc.localLinear] at hm

structure Checks (L : Regulators) (P : WordInput D) (q : Flux.Action D) (χ : Fin 3)
    (B : TestFamily) (z y w : ℂ) : Prop where
  canonical : shrink L = L
  products : ChosenProducts L P.rows P.endpoint.ends
  charts : Charts P.rows P.endpoint
  calculus : Gaps.Calculus P.G P.S q χ
  reflected : Gaps.MatesOn P.G P.S q ⊤
  chirality : Gaps.ThreeRays P.G P.S q
  compare : SingleFlux P.S P.carrier P.evolution P.rows P.endpoint q z y
  first : First P.rows P.endpoint B z y w
  short : Free.LatticeShort L

namespace Checks
variable {P : WordInput D} (h : Checks L P q χ B z y w)
include h

theorem checks : GramChecks L P B z y w :=
  ⟨h.canonical,h.products,h.charts,
    complete h.calculus h.reflected P.reflected h.compare
      ((Gaps.three_rays_iff h.calculus h.reflected).mp h.chirality) h.first
      (local_moments P.reflected h.canonical h.charts h.products) B,h.short⟩

theorem charged : ChargedLaw L z y w Interacting := h.checks.charged

theorem construct : Paper.SuperYangMills := h.checks.construct

end Checks
end ChargeLimit.Heat.Bridge
