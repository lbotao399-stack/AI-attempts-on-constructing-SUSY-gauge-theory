import ChargeLimit.BridgeConstruction
import ChargeLimit.BridgeList
import ChargeLimit.BridgeRays

/-! Replace all the calibration tests of the closed
variations by countable lists at unit separation. -/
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
variable {L : Regulators} {B : TestFamily} {r : ℕ → D}

theorem list_iff (hm : LocalMoments (A.data Ω.ends).moment)
    (ha : Reflected A) (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
    (hf : First A Ω B z y w) (hr : Total G r) :
    ListTest S C V A Ω q z y B r ↔ SingleFlux S C V A Ω q z y := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert hm.fields.positive
  let W := R.prior hm.invariant Z hm.fields
  have he : vacuumNumber (kinBase W) = (A.data Ω.ends).moment :=
    funext fun l => R.moment hm.invariant Z _ l
  obtain ⟨e⟩ := place ha W he
  let c := (divergence_iff (R.canonical hm.invariant Z hm.fields)).mp (hf.divergence ha W he)
  exact ⟨e.lift_list c ha b p hr,fun h => e.list_of_single c ha b p h B r⟩

structure Counted (L : Regulators) (P : WordInput D) (q : Flux.Action D) (χ : Fin 3)
    (B : TestFamily) (r : ℕ → D) (z y w : ℂ) : Prop where
  canonical : shrink L = L
  products : ChosenProducts L P.rows P.endpoint.ends
  charts : Charts P.rows P.endpoint
  calculus : Gaps.Calculus P.G P.S q χ
  reflected : Gaps.MatesOn P.G P.S q ⊤
  total : Total P.G r
  chirality : SpinList P.G P.S r q
  compare : ListTest P.S P.carrier P.evolution P.rows P.endpoint q z y B r
  first : First P.rows P.endpoint B z y w
  short : Free.LatticeShort L

variable {P : WordInput D}

theorem counted_iff (hr : Total P.G r) :
    Counted L P q χ B r z y w ↔ Checks L P q χ B z y w := by
  constructor
  · intro h
    have hm := local_moments P.reflected h.canonical h.charts h.products
    exact ⟨h.canonical,h.products,h.charts,h.calculus,h.reflected,
      (Gaps.three_rays_iff h.calculus h.reflected).mpr
        ((spin_iff h.calculus h.reflected hr).mp h.chirality),
      (list_iff hm P.reflected h.calculus h.reflected h.first hr).mp h.compare,h.first,h.short⟩
  intro h
  have hm := local_moments P.reflected h.canonical h.charts h.products
  exact ⟨h.canonical,h.products,h.charts,h.calculus,h.reflected,hr,
    (spin_iff h.calculus h.reflected hr).mpr
      ((Gaps.three_rays_iff h.calculus h.reflected).mp h.chirality),
    (list_iff hm P.reflected h.calculus h.reflected h.first hr).mpr h.compare,h.first,h.short⟩

theorem Counted.charged (h : Counted L P q χ B r z y w) :
    ChargedLaw L z y w Interacting := ((counted_iff h.total).mp h).charged

theorem Counted.construct (h : Counted L P q χ B r z y w) :
    Paper.SuperYangMills := ((counted_iff h.total).mp h).construct

end ChargeLimit.Heat.Bridge
