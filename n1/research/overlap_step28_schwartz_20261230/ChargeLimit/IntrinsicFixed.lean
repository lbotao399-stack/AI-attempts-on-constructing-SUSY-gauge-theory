import ChargeLimit.IntrinsicCanonical
import ChargeLimit.IntrinsicCompare

/-! No fitted coefficients and no extra reference hypothesis in
the signed, common-coefficient construction test. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}

lemma ward_of_law (h : ChargedLaw L z y w Interacting) (B : TestFamily) :
    WardLimit B L z y w := by
  apply (ward_limit_iff B).mpr
  obtain ⟨S,_,P,U,hs,hb,hu⟩ := h
  exact ⟨S,inferInstance,P,U,hs,hb,fun s => ⟨(hu s).1,trivial⟩⟩

lemma bounded (h : ChargedLaw L z y w Interacting) : BoundedLimit L := by
  obtain ⟨B⟩ := test_family_exists
  exact ((ward_table B).mp (ward_of_law h B)).1

def FixedLimit (B : TestFamily) (L : Regulators) :=
  let a := canonical B L.table
  a.good ∧ a.det ≠ 0 ∧ 0 < a.w ∧ a.z ≠ 0 ∧ WardLimit B L a.z a.y (a.w:ℂ)

lemma fixed_of_law (h : ChargedLaw L z y w Interacting) (B : TestFamily) :
    FixedLimit B L := by
  obtain ⟨hg,hd,hp,hz,ha⟩ := canonical_law h B
  exact ⟨hg,hd,hp,hz,ward_of_law ha B⟩

theorem fixed_iff (B : TestFamily) {g : Test} (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    FixedLimit B L ↔ ∃ z y w, WardLimit B L z y w := by
  constructor
  · rintro ⟨_,_,_,_,hh⟩
    exact ⟨_,_,_,hh⟩
  rintro ⟨_,_,_,h⟩
  exact fixed_of_law (h.separated hg hi he) B

theorem FixedLimit.construct (h : FixedLimit B L) {g : Test} (hg : Before g)
    (hi : (∫ x, g x) ≠ 0) (he : SeparatedSD L.table g) :
    Paper.SuperYangMills :=
  h.2.2.2.2.construct hg hi he

end ChargeLimit.Intrinsic
