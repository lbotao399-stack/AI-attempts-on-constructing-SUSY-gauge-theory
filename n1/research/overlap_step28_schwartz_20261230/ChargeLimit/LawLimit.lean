import ChargeLimit.Barycenter
import ChargeLimit.LawCriterion

/-! An exact criterion on the *one* signed lattice limit table for
a Wightman sector law with essentially bounded word readings. This
places no bound, finite or countable, on the number of sectors. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open GNS Physical
variable {L : Regulators}

structure BoundedLimit (L : Regulators) : Prop where
  converges : L.Converges
  regular : Regular L.table
  tests : LawTests L.table.moment

theorem BoundedLimit.law (h : BoundedLimit L) :
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (D : S → Data),
      SignedLimits L P D ∧ WordBounds P (fun s => (D s).moment) ∧
      (∀ᵐ s ∂P, WightmanData (D s)) ∧
      WordMean P (fun s => (D s).moment) L.table.moment := by
  obtain ⟨S,_,P,M,hp,hb,hm,hs⟩ := bounded_law_iff.mpr h.tests
  haveI := hp
  let D := fun s => Tubes.euclidean (M s)
  have he : M =ᵐ[P] fun s => (D s).moment := hs.mono fun _ g => g.reconstruct.2.symm
  have hw : ∀ᵐ s ∂P, WightmanData (D s) := hs.mono fun _ g => g.reconstruct.1
  have hh := hm.congr he
  refine ⟨S,inferInstance,P,D,signed_of_mean h.converges h.regular hw hh,?_,hw,hh⟩
  intro w
  obtain ⟨C,hC,hc⟩ := hb w
  refine ⟨C,hC,?_⟩
  filter_upwards [he,hc] with s ht hu
  rwa [← ht]

theorem bounded_limit_iff : BoundedLimit L ↔
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (D : S → Data),
      SignedLimits L P D ∧ WordBounds P (fun s => (D s).moment) ∧
      (∀ᵐ s ∂P, WightmanData (D s)) := by
  constructor
  · intro h
    obtain ⟨S,_,P,D,hl,hb,hs,_⟩ := h.law
    exact ⟨S,inferInstance,P,D,hl,hb,hs⟩
  rintro ⟨S,_,P,D,hl,hb,hs⟩
  obtain ⟨hr,hm⟩ := hl.bounded_mean hs hb
  exact ⟨hl.converges,hr,bounded_law_iff.mp
    ⟨S,inferInstance,P,_,hl.probability,hb,hm,hs.mono fun _ => moment_axioms⟩⟩

theorem bounded_reproduction : BoundedLimit L ↔
    L.Converges ∧ ∃ m : Word → ℂ, LawTests m ∧ ∀ n, Agrees L.table (Tubes.euclidean m) n := by
  constructor
  · intro h
    obtain ⟨hr,he⟩ := h.tests.1.table
    exact ⟨h.converges,_,h.tests,(agrees_iff h.regular hr).mpr he.symm⟩
  rintro ⟨hc,m,hs,ha⟩
  obtain ⟨hr,he⟩ := hs.1.table
  have ht := hr.congr ha
  have hm := ((agrees_iff ht hr).mp ha).trans he
  exact ⟨hc,ht,by rwa [hm]⟩

end ChargeLimit.Ordered
