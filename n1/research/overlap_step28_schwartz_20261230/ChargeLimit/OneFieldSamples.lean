import ChargeLimit.OneFieldLine

/-! One-field spectral support from a countable set of scalar quadratures. Each quadrature involves exactly two letters in the vacuum expectation. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Ordered

def probes (B : TestFamily) : Set Test := (dense_outside B).choose

lemma countable (B : TestFamily) : (probes B).Countable :=
  (dense_outside B).choose_spec.1

lemma valid (B : TestFamily) : probes B ⊆ outside :=
  (dense_outside B).choose_spec.2.1

lemma dense (B : TestFamily) : outside ⊆ closure (probes B) :=
  (dense_outside B).choose_spec.2.2

def Samples (B : TestFamily) (m : Word → ℂ) : Prop :=
  ∀ g ∈ probes B, ∀ d : Paper.Field, ∀ f ∈ B.letters, zeroTest m g [(d,f)]

theorem samples_of_spectrum (B : TestFamily) (W : SectorBase T) (h : SpectrumCondition T) :
    Samples B (vacuumNumber (kinBase W)) :=
  fun g hg d f _ => (zeroTest_iff W g [(d,f)]).mpr (h g (valid B hg) (vec (kinBase W) [(d,f)]))

lemma smear_cont (W : SectorBase T) (u : T.H) :
    Continuous fun f => (translations W).smear f u :=
  ((translations W).A.continuous.subtype_val).clm_apply continuous_const

theorem Samples.forward (W : SectorBase T) (h : Samples B (vacuumNumber (kinBase W)))
    (d : Paper.Field) (f : Test) : Forward W (vec (kinBase W) [(d,f)]) := by
  intro g hg
  let v := fun f => (vec (kinBase W) [(d,f)] : T.H)
  have hc : Continuous v := continuous_slot W [] [] d
  have he (a : Test) (ha : a ∈ probes B) : (translations W).smear a (v f) = 0 := by
    apply closure_minimal (s:=B.letters) (t:={b | (translations W).smear a (v b) = 0}) _
      (isClosed_eq (((translations W).smear a).continuous.comp hc) continuous_const)
      (B.dense_letters f)
    exact fun b hb => (zeroTest_iff W a _).mp (h a ha d b hb)
  exact closure_minimal (s:=probes B) (t:={a | (translations W).smear a (v f) = 0})
    he (isClosed_eq (smear_cont W _) continuous_const) (dense B hg)

end ChargeLimit.OneField
