import ChargeLimit.ScreenSector

/-! The reduced equations commute with an arbitrary probability mean. Countability applies to the chosen rows before any extension to operators. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → QuantumTheory}

lemma combined
    (hw : ∀ᵐ s ∂P, IsWightman (U s)) :
    ∀ᵐ s ∂P, LocalMoments (sector (U s)).moment := by
  filter_upwards [hw] with s W
  have ha := moment_axioms (numbers_of_sector (D:=sector (U s)) W (fun _ _ _ _ => rfl))
  exact ⟨ha.fields,ha.invariant⟩

theorem screen_mean [IsProbabilityMeasure P]
    (hm : WordMean P (fun s => (sector (U s)).moment) D.moment)
    (hw : ∀ᵐ s ∂P, IsWightman (U s)) :
    Surface B D.moment z y w ↔ ∀ᵐ s ∂P, Surface B (sector (U s)).moment z y w := by
  have ht := combined hw
  constructor
  · rintro ⟨hn,hc,hr⟩
    have he : ∀ᵐ s ∂P, Rows B (sector (U s)).moment z y w := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
      exact (hm.square_zero ht _).mp (hr i hi)
    filter_upwards [(hm.clock_zero ht z y).mp hc,he] with s hv hh
    exact ⟨hn,hv,hh⟩
  intro h
  obtain ⟨_,ha⟩ := h.exists
  exact ⟨ha.1,(hm.clock_zero ht z y).mpr (h.mono fun _ g => g.2.1),
    fun i hi => (hm.square_zero ht _).mpr (h.mono fun _ g => g.2.2 i hi)⟩

theorem mean_iff [IsProbabilityMeasure P]
    (hm : WordMean P (fun s => (sector (U s)).moment) D.moment)
    (hw : ∀ᵐ s ∂P, IsWightman (U s)) (ha : Averages P U D 2) (B : TestFamily) :
    Ward.Tests D.moment z y w ↔
      Intrinsic.SilentPairs B D z y ∧ Surface B D.moment z y w := by
  rw [hm.ward_iff (combined hw),Intrinsic.mean_iff ha hw,screen_mean hm hw,← eventually_and]
  exact eventually_congr (hw.mono fun _ W => sector_test W B)

theorem scalar_iff (hb : BoundedLimit L) :
    WardLimit B L z y w ↔ Intrinsic.SilentPairs B L.table z y ∧ Surface B L.table.moment z y w := by
  obtain ⟨S,_,P,D,h,hb',hs,_⟩ := hb.law
  haveI := h.probability
  obtain ⟨U,hu,hr,hw⟩ := h.representatives IsWightman hb'
    (hs.mono fun _ t => ⟨t.model,t.wightman t.energy,t.agrees⟩)
  have he : ∀ᵐ s ∂P, WightmanData (sector (U s)) :=
    Eventually.of_forall fun s => numbers_of_sector (hw s) (fun _ _ _ _ => rfl)
  rw [ward_table B,and_iff_right hb]
  exact mean_iff (hu.bounded_mean he hr).2 (Eventually.of_forall hw) (Intrinsic.averages hu) B

end ChargeLimit.Screen
