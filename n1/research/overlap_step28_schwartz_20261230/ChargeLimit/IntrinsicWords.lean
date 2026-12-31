import ChargeLimit.IntrinsicMeasurable
import ChargeLimit.MomentConstruction

/-! Word functions alone as witnesses. The spectrum, the fourth
order Wick exclusion, and measurability of the normalized triple
are derived. The signed limit comparison is required at all orders. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open GNS
variable {m : Word → ℂ}

def WordTests (B : TestFamily) (m : Word → ℂ) :=
  let a := canonical B (Tubes.euclidean m)
  LocalMoments m ∧ Ergodic (entry m) ∧ RunningTwoPoint m ∧ a.regular ∧
    Ward.Counted B m a.z a.y (a.w:ℂ)

lemma WordTests.axioms (h : WordTests B m) : MomentAxioms m :=
  ⟨((Ward.counted_iff B h.1).mp h.2.2.2.2).spectral h.1,h.2.1⟩

theorem word_iff (B : TestFamily) (m : Word → ℂ) :
    WordTests B m ↔ MomentAxioms m ∧ Normalized B (Tubes.euclidean m) := by
  constructor
  · intro h
    obtain ⟨hw,hm⟩ := h.axioms.reconstruct
    exact ⟨h.axioms,⟨hw,hm.symm ▸ h.2.2.1⟩,h.2.2.2.1,by rw [hm]; exact h.2.2.2.2⟩
  rintro ⟨ha,⟨_,hr⟩,hg,hc⟩
  rw [ha.reconstruct.2] at hr hc
  exact ⟨⟨ha.fields,ha.invariant⟩,ha.ergodic,hr,hg,hc⟩

def WordConstruction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (M : S → Word → ℂ),
    SignedLimits L P (fun s => Tubes.euclidean (M s)) ∧ ∀ᵐ s ∂P, WordTests B (M s)

theorem word_criterion (B : TestFamily) : Paper.SuperYangMills ↔ WordConstruction B := by
  constructor
  · intro h
    obtain ⟨L,S,_,P,U,hs,ht⟩ := (criterion B).mp h
    have ha := ht.mono fun _ hh => euclidean_agrees hh.1.1
    refine ⟨L,S,inferInstance,P,fun s => (U s).moment,hs.congr ha,?_⟩
    filter_upwards [ht,ha] with s hn he
    have hm := moment_axioms hn.1.1
    apply (word_iff B _).mpr
    refine ⟨hm,(normalized_iff B _).mpr ⟨⟨hm.reconstruct.1,hm.reconstruct.2.symm ▸ hn.1.2⟩,?_⟩⟩
    rw [dataScore,← measurements_eq B (D:=U s) (fun k _ => he k)]
    exact ((normalized_iff B _).mp hn).2
  rintro ⟨L,S,_,P,M,hs,ht⟩
  exact (criterion B).mpr ⟨L,S,inferInstance,P,_,hs,ht.mono fun _ h => ((word_iff B _).mp h).2⟩

end ChargeLimit.Intrinsic
