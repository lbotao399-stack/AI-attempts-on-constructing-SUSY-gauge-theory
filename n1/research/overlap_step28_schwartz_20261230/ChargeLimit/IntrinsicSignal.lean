import ChargeLimit.IntrinsicSix
import ChargeLimit.IntrinsicActive

/-! Both nonvanishing conditions can be met inside a countable set
chosen before the limit. No common active sector is required. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}
open GNS

theorem channel_exists (h : ChargedLaw L z y w Interacting) (B : TestFamily) :
    ∃ c : Channel B, c.weight L.table ≠ 0 := by
  obtain ⟨S,_,P,U,hl,hb,hc⟩ := h
  haveI := hl.probability
  let W := fun s => (hc s).1.1
  have hs : ∀ᵐ s ∂P, WightmanData (sector (U s)) :=
    Eventually.of_forall fun s => numbers_of_sector (W s) (fun _ _ _ _ => rfl)
  have hh := (hl.bounded_mean hs hb).2
  obtain ⟨F,hF⟩ := (raw_three W hh).represents
  have h₂ := Born.at_order W hh hF (by decide : 2 ≤ 3)
  by_contra! hz
  have he : ∀ᵐ s ∂P, ∀ c : Channel B, response (kin (W s)) c.1 c.2.2 = 0 := by
    refine ae_all_iff.mpr fun c => ?_
    have hn := hz c
    rw [Channel.weight,weight2,extract_eq _ h₂] at hn
    exact norm_ae_zero hF W hn
  obtain ⟨s,hu⟩ := he.exists
  obtain ⟨A,_⟩ := (hc s).1.2
  obtain ⟨β,r,g,hg⟩ := response_countable (W s) (connected_of_interacting _ (hc s).2) A B
  exact hg (hu (β,⟨r,g⟩))

theorem good_exists (h : ChargedLaw L z y w Interacting) (B : TestFamily) :
    ∃ i : Index B, (sample L.table i).good := by
  obtain ⟨p,hp⟩ := active h B
  obtain ⟨c,hc⟩ := channel_exists h B
  exact ⟨(p,c),hp,hc⟩

end ChargeLimit.Intrinsic
