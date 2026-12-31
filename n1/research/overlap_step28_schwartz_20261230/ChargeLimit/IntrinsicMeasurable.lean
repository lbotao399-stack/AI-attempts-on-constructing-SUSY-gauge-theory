import ChargeLimit.IntrinsicGraph
import ChargeLimit.IntrinsicMeasured
import ChargeLimit.IntrinsicCover

/-! The phase-fixed coefficients are strongly measurable up to a
null set. Only the ordered data require initial measurability. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {U : S → Data}
variable {r : S → Six}

lemma Measured.good (h : Measured P r) : NullMeasurableSet {s | (r s).good} P :=
  (h.divT.nullMeasurable (measurableSet_singleton 0).compl).inter
    (h.weight.nullMeasurable (measurableSet_singleton 0).compl)

lemma Measured.triple (h : Measured P r) : AEMeasurable (fun s => (r s).triple) P := by
  have hd : AEMeasurable (fun s => (r s).det) P :=
    (h.divT.mul h.actS).sub (h.divS.mul h.actT)
  have hw : AEMeasurable (fun s => (r s).w) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable
      (Complex.measurable_re.comp_aemeasurable (h.energy.div h.weight))
  have hm := Complex.continuous_ofReal.measurable.comp_aemeasurable hw
  have hz : AEMeasurable (fun s => (r s).z) P :=
    ((h.divT.mul hm).mul h.weight).div hd
  have hy : AEMeasurable (fun s => (r s).y) P :=
    ((h.divS.neg.mul hm).mul h.weight).div hd
  exact hz.prodMk (hy.prodMk hw)

theorem measurable (hd : MeasuredData P U) (hn : ∀ᵐ s ∂P, Normalized B (U s)) :
    AEStronglyMeasurable (fun s => (canonical B (U s)).triple) P := by
  haveI := index_countable B
  have hw : ∀ᵐ s ∂P, WightmanData (U s) := hn.mono fun _ h => h.1.1
  exact cover (G:=fun i : Index B => {s | (sample (U s) i).good})
    (r:=fun i s => (sample (U s) i).triple) (fun i => (measured hd hw i).good)
    (fun i => (measured hd hw i).triple) (hn.mono fun _ h => h.systems.1)
    (hn.mono fun _ h => h.agree)

theorem measured_criterion (B : TestFamily) : Paper.SuperYangMills ↔
    ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (U : S → Data),
      SignedLimits L P U ∧ (∀ᵐ s ∂P, Normalized B (U s)) ∧
      AEStronglyMeasurable (fun s => (canonical B (U s)).triple) P := by
  rw [criterion B]
  constructor
  · rintro ⟨L,S,_,P,U,hl,h⟩
    exact ⟨L,S,inferInstance,P,U,hl,h,measurable hl.measured h⟩
  rintro ⟨L,S,_,P,U,hl,h,_⟩
  exact ⟨L,S,inferInstance,P,U,hl,h⟩

end ChargeLimit.Intrinsic
