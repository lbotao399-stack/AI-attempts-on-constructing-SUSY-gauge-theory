import ChargeLimit.AxialDensity
import ChargeLimit.TwoScales

/-! A sufficient condition without a supplied vacuum rank bound,
a long-range lower bound, or a short-distance four-point estimate.
The density assumption on the scalar translation quotient is essential
to this argument. -/
noncomputable section
open Paper MeasureTheory
namespace ChargeLimit.Ordered
open GNS Physical Tubes

def OnePairConstruction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (g : Test),
    L.Converges ∧ Finite.Protected L ∧ Regular L.table ∧ SpectralMoments L.table.moment ∧
    AxialSpan L.table.moment ∧ Before g ∧ (∫ x, g x) ≠ 0 ∧
    PairWindow L g 2 ∧ Passes B (measurements B L.table)

theorem axial_of_dense {L : Regulators} (hc : L.Converges) (hp : Finite.Protected L)
    (hr : Regular L.table) (hs : SpectralMoments L.table.moment) (hd : AxialSpan L.table.moment) :
    AxialLimit L :=
  ⟨hc,hp,hr,hs,(axial_span_iff hs.fields hs.invariant (axial_zeros hp hc)).mp hd⟩

theorem one_pair_suffices (B : TestFamily) :
    OnePairConstruction B → Paper.SuperYangMills := by
  rintro ⟨L,g,hc,hp,hr,hs,hd,hg,hi,hw,hz⟩
  exact (axial_of_dense hc hp hr hs hd).construct B hg hi (by norm_num) hw hz

theorem TwoScaleConstruction.one_pair {B : TestFamily} (h : TwoScaleConstruction B) :
    OnePairConstruction B := by
  obtain ⟨L,g,h,hp,hg,hi,ho,hw,hz⟩ := h
  exact ⟨L,g,h.converges,hp,h.regular,h.spectral,(h.axial hp hg ho).frame.dense,hg,hi,hw,hz⟩

end ChargeLimit.Ordered
