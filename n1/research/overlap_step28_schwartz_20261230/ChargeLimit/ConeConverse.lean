import ChargeLimit.FrequencyConverse
import ChargeLimit.EnvelopeBoundary

/-! The multiplier tests on the unseparated moments imply the exact
operator spectrum condition after reconstruction. A cyclic set of
bras suffices since the smeared translations are bounded. -/
noncomputable section
open Paper MeasureTheory
open scoped InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered Realization Tubes
variable {T : QuantumTheory} {m : Word → ℂ} {g : Test}

def MomentumCuts (m : Word → ℂ) : Prop :=
  ∀ {k : ℕ} (l : Fin k → Paper.Field), Restricted (frequency (distribution m l))

namespace MomentumCuts
variable (W : SectorBase T) (h : MomentumCuts (vacuumNumber (kinBase W)))
include h

lemma integral_joined (hg : g ∈ outside) (p v : Word) :
    MeanValue volume (fun a => g a * vacuumNumber (kinBase W) (joined a p v)) 0 := by
  have ht := integral_later W (h (fun i => ((p ++ v).get i).1))
    (fun i => ((p ++ v).get i).2) hg p.length
  simp_rw [later_joined] at ht
  exact ⟨ht.1,ht.2⟩

lemma integral_entry (hg : g ∈ outside) (u p v : Word) :
    MeanValue volume
      (fun a => g a * entry (vacuumNumber (kinBase W)) u (joined a p v)) 0 := by
  induction u generalizing p with
  | nil => exact integral_joined W h hg p v
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    have ha := MeanValue.sum Finset.univ
      (fun i _ => (ih ((i,mirror f)::p)).scale (conjugation l i))
    simpa only [entry,joined,List.cons_append,mul_zero,Finset.sum_const_zero,
      Finset.mul_sum,mul_left_comm] using ha

lemma inner_vanish (hg : g ∈ outside) (u v : Word) :
    ⟪(vec (kinBase W) u:T.H),(translations W).smear g (vec (kinBase W) v)⟫_ℂ = 0 := by
  have ha := (innerSL ℂ (vec (kinBase W) u:T.H)).integral_comp_comm
    ((translations W).integrable g (vec (kinBase W) v))
  refine ha.symm.trans ?_
  refine Eq.trans (integral_congr_ae ?_) (integral_entry W h hg u [] v).mean
  filter_upwards with a
  have he := move (kinBase W) a 1 (ket v)
  rw [motion_shift,evaluation_ket,evaluation_ket] at he
  rw [map_smul,smul_eq_mul,joined,List.nil_append,← inner_eq,he]
  rfl

theorem vanishes (hg : g ∈ outside) (v : Word) :
    (translations W).smear g (vec (kinBase W) v) = 0 := by
  apply (total W).eq_of_inner_right ℂ
  intro p
  rw [inner_zero_right]
  induction p using atom_induction with
  | hz => simp
  | ha a b ha hb => rw [map_add,inner_add_left,ha,hb,add_zero]
  | hs z u => rw [map_smul,evaluation_ket,inner_smul_left,inner_vanish W h hg,mul_zero]

theorem spectrum : SpectrumCondition T := by
  obtain ⟨B⟩ := test_family_exists
  apply spectrum_codes W B (F:=outside) subset_closure
  exact fun f hf w => (zeroTest_iff W f _).mpr (vanishes W h hf _)

end MomentumCuts

theorem LocalMoments.positive_energy (hl : LocalMoments m) (hr : MomentumCuts m) :
    SpectralMoments m := by
  obtain ⟨T,W,_,he⟩ := hl.cyclic
  refine ⟨hl.fields,hl.invariant,?_⟩
  rw [← he] at hr ⊢
  exact Realization.energy W (MomentumCuts.spectrum W hr)

theorem LocalMoments.spectral_iff (hl : LocalMoments m) :
    SpectralMoments m ↔ MomentumCuts m :=
  ⟨fun h _ l => h.restricted l,hl.positive_energy⟩

end ChargeLimit.GNS

namespace ChargeLimit.Reconstruction
open Ordered GNS
variable {D : Data}

theorem Envelope.spectral (he : Envelope D) (hl : LocalMoments D.moment) :
    SpectralMoments D.moment :=
  hl.positive_energy fun l => (envelope_iff.mp he l).cuts

end ChargeLimit.Reconstruction
