import ChargeLimit.IntrinsicSectorFit
import ChargeLimit.IntrinsicFixed
import ChargeLimit.RunningConstruction

/-! Exact scalar criterion, without a common triple, vacuum
bounds for the mixture, or a separate four-point input. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open GNS

def Normalized (B : TestFamily) (D : Data) :=
  let a := canonical B D
  RunningData D ∧ a.regular ∧ Ward.Counted B D.moment a.z a.y (a.w:ℂ)

theorem normalized_iff (B : TestFamily) (D : Data) :
    Normalized B D ↔ RunningData D ∧ dataScore B D = 0 := by
  constructor
  · rintro ⟨hr,_,ht⟩
    have hm := moment_axioms hr.1
    have hl : LocalMoments D.moment := ⟨hm.fields,hm.invariant⟩
    obtain ⟨T,W,⟨A,_⟩,ha⟩ := (charged_iff D).mp ⟨hr.1,(Ward.counted_iff B hl).mp ht⟩
    have hi : Interacting T := (interacting_iff_two W A).mpr
      ((moment_of_agrees W ha) ▸ hr.2)
    exact (running_valid_iff B D).mpr ⟨T,⟨W,hi,⟨A⟩⟩,ha⟩
  intro h
  obtain ⟨T,hv,ha⟩ := (running_valid_iff B D).mp h
  obtain ⟨hh,ht⟩ := fit hv ha B
  exact ⟨h.1,hh,ht.counted B⟩

def Construction (B : TestFamily) : Prop :=
  ∃ (L : Regulators) (S : Type) (_ : MeasurableSpace S) (P : Measure S) (D : S → Data),
    SignedLimits L P D ∧ ∀ᵐ s ∂P, Normalized B (D s)

theorem criterion (B : TestFamily) : Paper.SuperYangMills ↔ Construction B := by
  rw [running_criterion B]
  constructor
  · rintro ⟨L,S,_,P,U,hl,hr,hz⟩
    refine ⟨L,S,inferInstance,P,U,hl,?_⟩
    have he := (hl.zero_of_wightman B (hr.mono fun _ => And.left)).mp hz
    exact (hr.and he).mono fun s => (normalized_iff B (U s)).mpr
  rintro ⟨L,S,_,P,U,hl,hc⟩
  have hs := hc.mono fun s => (normalized_iff B (U s)).mp
  have hr := hs.mono fun _ => And.left
  exact ⟨L,S,inferInstance,P,U,hl,hr,
    (hl.zero_of_wightman B (hr.mono fun _ => And.left)).mpr (hs.mono fun _ => And.right)⟩

end ChargeLimit.Intrinsic
