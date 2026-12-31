import ChargeLimit.FiniteRegular
import ChargeLimit.FiniteTables
import ChargeLimit.EnergyMean

/-! In a finite mixture the single aggregate energy inequality is
an exact replacement for every sector spectrum assumption. The
finiteness here refers only to distinct ordered tables. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered.SignedLimits
open GNS Physical
variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data} {L : Regulators}
  (h : SignedLimits L P D) (hf : FiniteTables P D)
include h hf

theorem word_mean (hs : ∀ᵐ s ∂P, Ordered.Regular (D s)) :
    Ordered.Regular L.table ∧ WordMean P (fun s => (D s).moment) L.table.moment := by
  obtain ⟨ι,F,R,p,hr,_,hm⟩ := h.list_tables hf hs
  have hg : Superposition L.table (fun i => D (R i)) p := by
    refine ⟨hr,?_⟩
    intro k l f he
    exact (h.limits l f he).2.limUnder_eq.trans
      (hm (fun A => A.get l f) (fun _ _ ha => ha k l f he)).mean
  refine ⟨hg.regular_sum,fun w => ?_⟩
  rw [hg.moment]
  exact hm (fun A => A.moment w) (fun _ _ ha => (ha w.length).moment w)

theorem finite_energy_iff (hs : ∀ᵐ s ∂P, BasicData (D s)) :
    EnergyNumbers (entry L.table.moment) ↔ ∀ᵐ s ∂P, WightmanData (D s) := by
  haveI := h.probability
  obtain ⟨hr,hm⟩ := h.word_mean hf (hs.mono fun _ g => g.regular)
  exact hm.energy_iff hr hs

theorem finite_models (hs : ∀ᵐ s ∂P, WightmanData (D s)) :
    ∃ R : S → QuantumTheory, (∀ᵐ s ∂P, IsWightman (R s)) ∧ Matches P D R ∧ FiniteSectors P R := by
  classical
  haveI := h.probability
  obtain ⟨ι,F,R,p,hr,ha,_⟩ := h.list_tables hf hs
  obtain ⟨_,i₀,_⟩ := ha.exists
  let u (s : S) := if he : ∃ i, ∀ k, Agrees (D s) (D (R i)) k then he.choose else i₀
  let M (i : ι) := (hr i).model
  refine ⟨M ∘ u,Eventually.of_forall (fun s => (hr (u s)).wightman (hr (u s)).energy),?_,
    ⟨Set.range M,Set.finite_range _,Eventually.of_forall fun s => Set.mem_range_self _⟩⟩
  filter_upwards [ha] with s he
  have hu : ∀ k, Agrees (D s) (D (R (u s))) k := by
    rw [show u s = he.choose from dif_pos he]
    exact he.choose_spec
  exact fun k l f ht => (hu k l f ht).trans ((hr (u s)).agrees k l f ht)

end ChargeLimit.Ordered.SignedLimits
