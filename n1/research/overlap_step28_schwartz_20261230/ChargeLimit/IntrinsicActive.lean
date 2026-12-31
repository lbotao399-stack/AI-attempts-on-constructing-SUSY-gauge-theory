import ChargeLimit.IntrinsicSilent

/-! The sign-definite reflected norm prevents cancellation across
sectors, including a nonatomic mixture with a common charge law. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open GNS
variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → QuantumTheory}

theorem mean_iff (hm : Averages P U D 2) (hw : ∀ᵐ s ∂P, IsWightman (U s))
    (B : TestFamily) (z y : ℂ) :
    SilentPairs B D z y ↔ ∀ᵐ s ∂P, conserved (U s) z y :=
  ⟨fun h => (LatticeWard.reflected_mean B hm hw z y).mp h.reflected,
    fun h p => p.vanish ((averaged_iff hm hw z y).mpr h)⟩

theorem bounded_iff (hb : BoundedLimit L) (B : TestFamily) (z y : ℂ) :
    SilentPairs B L.table z y ↔ Quiet B L z y := by
  obtain ⟨S,_,P,U,hm,hw,_⟩ := aggregate_law hb
  rw [mean_iff hm hw,quiet_iff_pair hb,averaged_iff hm hw]

def Active (B : TestFamily) (D : Data) : Prop := ∃ p : Slot B, p.read D 0 1 ≠ 0

theorem sector_active (W : IsWightman R) (A : Supersymmetry R) (hi : Interacting R)
    (B : TestFamily) : Active B (sector R) := by
  unfold Active
  by_contra! hn
  exact Anomaly.nonconservation W A hi ((sector_iff W B _ _).mp hn)

lemma averages (hl : SignedLimits L P (fun s => sector (U s))) :
    Averages P U L.table 2 := by
  intro l q hq
  obtain ⟨hi,ht⟩ := hl.limits l q hq
  exact ⟨hi,tendsto_nhds_unique (hl.converges.limit l q hq) ht⟩

theorem active (h : ChargedLaw L z y w Interacting) (B : TestFamily) :
    Active B L.table := by
  obtain ⟨S,_,P,U,hs,_,hc⟩ := h
  haveI := hs.probability
  have hw : ∀ᵐ s ∂P, IsWightman (U s) := Eventually.of_forall fun s => (hc s).1.1
  unfold Active
  by_contra! hn
  obtain ⟨s,he⟩ := ((mean_iff (averages hs) hw B 0 1).mp hn).exists
  obtain ⟨A,_⟩ := (hc s).1.2
  exact Anomaly.nonconservation (hc s).1.1 A (hc s).2 he

end ChargeLimit.Intrinsic
