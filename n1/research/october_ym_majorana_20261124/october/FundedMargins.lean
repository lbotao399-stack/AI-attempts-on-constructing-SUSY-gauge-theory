-- SPDX-License-Identifier: Apache-2.0
import YM.R2I.Campaign.Accepted
import YM.UVExtension.Poppy.Fountain

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.FullVolume YM.Extraction YM.UVExtension YM.UVExtension.Fallow YM.UVExtension.Poppy
open YM.PhysicalNext.Repeat.Legato YM.PhysicalNext.Repeat.Daisy.Charity.RG12
open Filter
open scoped Topology

/-- The forward differences used by the two numerator conventions act on the
    same lattice function, with identical unit jumps and complex factor. -/
private theorem rake_kernel {n : ℕ} (t : ℝ) (l : List (Axel n)) (Z : Tabletop n → ℂ) :
    rake t Z l = deltas t (l.map drive) Z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change climbing t (rake t Z l) a = delta (drive a) t (deltas t (l.map drive) Z)
    rw [ih]
    rfl

/-- Every fixed period and word have one limiting real-trajectory kernel for
    all compact position stencils and all derivative horizons in Margins. -/
theorem all_margins {G : Gauge} {C : Family G} (bounds : FixedBounds C)
    (purchased : Purchased C Extraction.Sequence.full) (p n : ℕ) (v : Fin n → C.book.Token) :
    ∃ z : Points n → ℂ, ∀ k : ℕ, Margins C n p k v z := by
  obtain ⟨z,tuned⟩ := established bounds Extraction.Sequence.full p v purchased
  let Z := fun N => lifted C N p v
  have grids : Meets (NoHit C.S p n) (Ink C.S Z) z := tuned
  have shelf (k : ℕ) : Shelf C.S (NoHit C.S p n) Z (k+1) := by
    refine ⟨fun i _ K hK hcompact => ?_⟩
    simpa only [Z, rake_kernel, gKernel] using bounds.confines v i p hK hcompact
  have openSet := nohitOpen C.S p n
  have cluster : Cluster C Extraction.Sequence.full p n Z z := Cluster.earned tuned
  refine ⟨z,fun k => ⟨?_,grids,?_,?_,?_⟩⟩
  · intro t ht
    have h := pudding Extraction.Sequence.full cluster t ht
    exact ⟨h.1,h.2.congr' (Eventually.of_forall fun N => at_probe p N t v)⟩
  · intro u hu
    apply uphol openSet (stroke u openSet (F:=Z) ?_)
    apply seasoning openSet grids (shelf k)
    simpa only [List.length_map] using hu
  · intro u hu
    exact seasoning openSet grids (shelf k) u hu
  · intro u a x hu hx
    exact actually a openSet grids (shelf k) u hu x hx

theorem funded_margins {G : Gauge} (hG : G.Simple) {R : Run G} {T : Campaign R}
    {Δ : Decal G} (W : Campaign.Pillars R T) (paid : R2I.Funded Δ R T) (p n : ℕ)
    (v : Fin n → R.family.book.Token) :
    ∃ z : Points n → ℂ, ∀ k : ℕ, Margins R.family n p k v z := by
  have crystal := paid.jewel W hG
  exact all_margins crystal.deployed (Campaign.purchased crystal.curves W paid.wild) p n v

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.all_margins
#print axioms OctoberRecovery.Sharp.funded_margins
