import ChargeLimit.BornFixed
import ChargeLimit.BornExact
import ChargeLimit.BornSupportRows
import ChargeLimit.BornDirac

/-! A version of the signed construction test with no unknown
coefficients. The other parts of the Ward test remain in force. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget Tubes
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}
variable {D E : Data} {L K : Regulators}
variable {q : 𝓢(Points 2,ℂ)}
variable {B₀ : TestFamily} {g : Test}

def FixedTest (C : TestFamily) (L : Regulators) (q : 𝓢(Points 2,ℂ)) :=
  Witness L.table q ∧
    ∃ (α : Fin 2) (n : ℕ) (f : Test) (hf : f ∈ supported n),
      weight2 L.table α hf ≠ 0 ∧
      WardLimit C L (leading L.table q α hf)
        (leading L.table q α hf * ratio L.table q) (magnitude L.table α hf)

lemma fixed_of_law (hc : ChargedLaw L z y w Interacting) (hq : Witness L.table q)
    (C : TestFamily) : FixedTest C L q := by
  obtain ⟨α,n,f,hf,hp,_,_,hv⟩ := calibrated hc hq
  refine ⟨hq,α,n,f,hf,hp,(ward_limit_iff C).mpr ?_⟩
  obtain ⟨S,_,P,U,hs,hb,hu⟩ := hv
  exact ⟨S,inferInstance,P,U,hs,hb,fun s => ⟨(hu s).1,trivial⟩⟩

theorem fixed_iff (hq : Witness L.table q) (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    FixedTest B₀ L q ↔ ∃ z y w, WardLimit B₀ L z y w := by
  constructor
  · rintro ⟨_,α,n,f,hf,_,hh⟩
    exact ⟨_,_,_,hh⟩
  rintro ⟨_,_,_,h⟩
  exact fixed_of_law (h.separated hg hi he) hq B₀

theorem FixedTest.construct (h : FixedTest B₀ L q) (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    Paper.SuperYangMills := by
  obtain ⟨_,_,_,_,_,_,ht⟩ := h
  exact ht.construct hg hi he

end ChargeLimit.Born
