import ChargeLimit.WardMeans
import ChargeLimit.LawLimit
import ChargeLimit.OperatorLimit

/-! One aggregate list of word numbers with a fixed triple. Neither
Hilbert space data nor spectral estimates nor a choice of holomorphic
extension appear among the tests. The signed lattice table is compared
with the canonical transform at every order. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical GNS
variable (B : TestFamily) {L : Regulators} {z y w : ℂ}

def WardLimit (L : Regulators) (z y w : ℂ) : Prop :=
  L.Converges ∧ ∃ m : Word → ℂ, LocalMoments m ∧ VacuumBounds m ∧ ShearTest m ∧
    Ward.Counted B m z y w ∧ ∀ k, Agrees L.table (Tubes.euclidean m) k

theorem ward_table : WardLimit B L z y w ↔
    BoundedLimit L ∧ Ward.Tests L.table.moment z y w := by
  constructor
  · rintro ⟨hc,m,hl,hv,ht,hw,ha⟩
    have he := (Ward.counted_iff B hl).mp hw
    have hs := he.spectral hl
    have hr := hs.table.1.congr ha
    have hm := ((agrees_iff hr hs.table.1).mp ha).trans hs.table.2
    exact ⟨⟨hc,hr,hm.symm ▸ (show LawTests m from ⟨hs,hv,ht⟩)⟩,hm.symm ▸ he⟩
  rintro ⟨hl,hw⟩
  obtain ⟨hs,hv,ht⟩ := hl.tests
  exact ⟨hl.converges,_,⟨hs.fields,hs.invariant⟩,hv,ht,hw.counted B,
    (agrees_iff hl.regular hs.table.1).mpr hs.table.2.symm⟩

theorem ward_law_iff : WardLimit B L z y w ↔
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (D : S → Data),
      SignedLimits L P D ∧ WordBounds P (fun s => (D s).moment) ∧
      ∀ᵐ s ∂P, WightmanData (D s) ∧ Ward.Tests (D s).moment z y w := by
  rw [ward_table B]
  constructor
  · rintro ⟨hl,hw⟩
    obtain ⟨S,_,P,D,h,hb,hs,hm⟩ := hl.law
    haveI := h.probability
    have ht : ∀ᵐ s ∂P, LocalMoments (D s).moment :=
      hs.mono fun _ g => ⟨(moment_axioms g).fields,(moment_axioms g).invariant⟩
    exact ⟨S,inferInstance,P,D,h,hb,hs.and ((hm.ward_iff ht z y w).mp hw)⟩
  rintro ⟨S,_,P,D,h,hb,hs⟩
  haveI := h.probability
  have hw := hs.mono fun _ => And.left
  have ht : ∀ᵐ s ∂P, LocalMoments (D s).moment :=
    hw.mono fun _ g => ⟨(moment_axioms g).fields,(moment_axioms g).invariant⟩
  exact ⟨bounded_limit_iff.mpr ⟨S,inferInstance,P,D,h,hb,hw⟩,
    ((h.bounded_mean hw hb).2.ward_iff ht z y w).mpr (hs.mono fun _ => And.right)⟩

theorem charged_iff (D : Data) :
    WightmanData D ∧ Ward.Tests D.moment z y w ↔
      ∃ T : QuantumTheory, IsWightman T ∧ (∃ a : Supersymmetry T,
        a.z = z ∧ a.y = y ∧ a.w = w) ∧ ∀ k, Agrees D (sector T) k := by
  constructor
  · rintro ⟨h,hw⟩
    let W := h.wightman h.energy
    rw [← h.number (kin W),Ward.criterion (base W)] at hw
    exact ⟨h.model,W,(ward_iff (W:=h.baseModel) h.words).mp hw,h.agrees⟩
  rintro ⟨T,W,⟨a,rfl,rfl,rfl⟩,ha⟩
  refine ⟨numbers_of_sector W ha,?_⟩
  rw [moment_of_agrees W ha,Ward.criterion (base W)]
  exact CoreDomain.necessary W a

end ChargeLimit.Ordered
