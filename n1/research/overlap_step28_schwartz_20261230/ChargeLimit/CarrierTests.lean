import ChargeLimit.ProductReadings
import ChargeLimit.HeatWard

/-! One implication from separated signed comparisons, chart equalities
at interior heat points, regulated Ward limits and the short-distance test. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

open Reconstruction Coordinates Rotation
variable {L : Regulators} {V : UnitEnd K} {B : TestFamily} {z y w : ℂ}

def Rows.chart (A : Rows K) (V : UnitEnd K) {k : ℕ} (u : Reading k) : ℂ :=
  ∑ l, u.2 l * A.kernel V.ends l (Paper.euclidean u.1.val)

def Charts (A : Rows K) (V : UnitEnd K) : Prop :=
  ∀ k, ∃ n, ∀ p ∈ Rotation.probes (Rotation.panel k n),
    A.chart V p.val.1 = A.chart V p.val.2

namespace AllProducts
variable (h : AllProducts L A V.ends)
include h

lemma point {k : ℕ} (l : Fin k → Paper.Field) (x : ↥(chamber k)) :
    L.table.point l x = A.kernel V.ends l (Paper.euclidean x) := by
  obtain ⟨hc,hr⟩ := all_products_iff.mp h
  exact ((hr.agrees V.strong hc.localLinear k).point l x.property).trans
    ((A.provides V.ends l).sample_tendsto x.property).limUnder_eq

lemma value_eq {k : ℕ} (u : Reading k) : value L.table u = A.chart V u :=
  Finset.sum_congr rfl fun l _ => congrArg (u.2 l * ·) (h.point l u.1)

theorem charts_iff : Charts A V ↔ ChartTests L := by
  obtain ⟨hc,hr⟩ := all_products_iff.mp h
  have hd := Envelope.regular (hr.envelope V.strong hc.localLinear)
  refine forall_congr' fun k => exists_congr fun n => ?_
  unfold Compares
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [matches_iff hc hd,h.value_eq,h.value_eq]

theorem charged (ha : Reflected A) (hn : shrink L = L) (hr : Charts A V)
    (hw : WardLimits A V B z y w) (hs : Free.LatticeShort L) :
    ChargedLaw L z y w Interacting := by
  obtain ⟨hc,hd⟩ := all_products_iff.mp h
  exact hd.interacting hc ha hn (h.charts_iff.mp hr) B ((ha.ward_iff V).mp hw) hs

theorem construct (ha : Reflected A) (hn : shrink L = L) (hr : Charts A V)
    (hw : WardLimits A V B z y w) (hs : Free.LatticeShort L) :
    Paper.SuperYangMills :=
  (h.charged ha hn hr hw hs).construct

end AllProducts

structure CarrierChecks (L : Regulators) (A : Rows K) (V : UnitEnd K)
    (B : TestFamily) (z y w : ℂ) : Prop where
  canonical : shrink L = L
  products : ChosenProducts L A V.ends
  adjoint : Reflected A
  charts : Charts A V
  ward : WardLimits A V B z y w
  short : Free.LatticeShort L

theorem CarrierChecks.charged (h : CarrierChecks L A V B z y w) :
    ChargedLaw L z y w Interacting :=
  ((chosen_products_iff V.strong).mp h.products).charged h.adjoint h.canonical h.charts h.ward h.short

theorem CarrierChecks.construct (h : CarrierChecks L A V B z y w) : Paper.SuperYangMills :=
  h.charged.construct

end ChargeLimit.Heat
