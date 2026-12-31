import ChargeLimit.WardReturn
import ChargeLimit.EuclideanConstruction

/-! Use the very same probability law and operators in the lattice
limit and in the charge statement. In particular the output sectors
do not come from a new fit performed independently on each table. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Physical.OperatorLaw
open Ordered GNS Tubes
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}
  {T : QuantumTheory} {H : Unseparated T} (h : OperatorLaw H P R)
  {L : Regulators} {z y w : ℂ} {g : Test} {b : ℝ}
include h

theorem signed (hl : L.Converges) (ht : L.LimitOf T) :
    SignedLimits L P (fun s => sector (R s)) := by
  refine ⟨hl.cutoff,hl.positive,hl.spacing,hl.period,hl.coupling,hl.parity,h.probability,?_⟩
  intro k l f hf
  have ha := h.ordered l f hf
  exact ⟨ha.integrable,ha.mean.symm ▸ ht l f hf⟩

theorem physical (hl : L.Converges) (ht : L.LimitOf T)
    (hw : WardData H.V z y w) (hg : Before g) (hi : (∫ x, g x) ≠ 0)
    (hb : b < 8) (he : EuclideanEstimates L.table g b) :
    ∀ᵐ s ∂P, Interacting (R s) ∧
      ∃ a : Supersymmetry (R s), a.z = z ∧ a.y = y ∧ a.w = w := by
  have hu : ∀ᵐ s ∂P, WightmanData (sector (R s)) :=
    Eventually.of_forall fun s => numbers_of_sector (h.valid s) (fun _ _ _ _ => rfl)
  filter_upwards [(h.signed hl ht).running_euclidean hu hg hi hb he,
    (h.charges_iff z y w).mp hw] with s hr ha
  obtain ⟨a,hz,hv,hw'⟩ := ha
  have hx := hr.2
  rw [moment_of_agrees (E:=sector (R s)) (h.valid s) (fun _ _ _ _ => rfl)] at hx
  exact ⟨(interacting_iff_two (h.valid s) a).mpr hx,a,hz,hv,hw'⟩

theorem construct (hl : L.Converges) (ht : L.LimitOf T)
    (hw : WardData H.V z y w) (hg : Before g) (hi : (∫ x, g x) ≠ 0)
    (hb : b < 8) (he : EuclideanEstimates L.table g b) : Paper.SuperYangMills := by
  refine ⟨L.c,L.N,L.a,L.β,L.Z,S,inferInstance,P,R,hl.cutoff,hl.positive,hl.spacing,
    hl.period,hl.coupling,hl.parity,h.probability,?_,(h.signed hl ht).limits⟩
  filter_upwards [h.physical hl ht hw hg hi hb he] with s hs
  exact ⟨h.valid s,hs.1,⟨hs.2.choose⟩⟩

end ChargeLimit.Physical.OperatorLaw

namespace ChargeLimit.Physical.Unseparated
open Ordered Vacua Tubes
variable {T : QuantumTheory} (H : Unseparated T)
  {L : Regulators} {z y w : ℂ} {g : Test}

theorem construct (hd : Vacua.Fixed H.W ≤ T.domain) (hr : RegularShear H.W)
    (hl : L.Converges) (ht : L.LimitOf T) (hw : WardData H.V z y w)
    (hg : Before g) (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    Paper.SuperYangMills := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := H.resolve hd hr
  exact h.construct hl ht hw hg hi (by norm_num) (he.estimates hg.compact)

end ChargeLimit.Physical.Unseparated
