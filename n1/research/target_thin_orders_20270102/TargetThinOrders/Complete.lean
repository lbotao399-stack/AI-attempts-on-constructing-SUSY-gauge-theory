import TargetThinOrders.Slots

/-! The contact of a complete spin pair is exactly minus the identity in the raw word. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability
open TargetThinVolume (vacuum)
open TargetLocalPairMass TargetOccupationCoefficients
open TargetThinGluino TargetThinNull TargetThinAnnihilator TargetThinPressure
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {k : ℕ}
theorem complete_step (β : ℝ) (c : SU2 → ℝ) (U : Links N) (P : List (Component N))
    {q : Slot N} {l : List (Slot N)} (h : q ∉ l) :
    fused β c U (preRaw P (centers (slots (q::l)))) =
      fused β c U (preRaw (P ++ [pairs N (q,false), pairs N (q,true)]) (centers (slots l))) -
        fused β c U (preRaw P (centers (slots l))) := by
  let i := pairs N (q,false)
  let j := pairs N (q,true)
  have h₁ := peel_end (β := β) (c := c) P (j::slots l) i U
  have h₂ := peel_end (β := β) (c := c) (P++[i]) (slots l) j U
  have ej : partner i = j := slot_flip q
  have ei : partner j = i := slot_partner q
  have ev : (-1:ℂ)^(slots l).length = 1 := by
    rw [slots_length,pow_mul]
    norm_num
  have ph : edgePhase i (j::slots l) = -1 := by
    rw [edgePhase,ej,show charge N i j = 1 from slot_charge q,List.length_cons,pow_succ,ev]
    ring
  rw [ej,front (outside h true),ev,one_smul,ph,neg_one_mul,sub_neg_eq_add] at h₁
  rw [ei,centers_absent (outside h false),show preRaw (P++[i]) 0 = 0 from mul_zero _,
    map_zero,mul_zero,sub_zero,List.append_assoc] at h₂
  rw [slots]
  exact eq_sub_iff_add_eq.mpr (h₁.symm.trans h₂.symm)

theorem packed (β : ℝ) (c : SU2 → ℝ) (U : Links N)
    {l : List (Slot N)} (h : l.Nodup) (P : List (Component N)) :
    fused β c U (preRaw P (centers (slots l))) =
      density β c (fun _ => word P * TargetDistinctPairContacts.word l 1) U := by
  induction l generalizing P with
  | nil =>
    simpa [slots,centers,TargetDistinctPairContacts.word] using
      fused_raw (β := β) (c := c) P U
  | cons q l ih =>
    obtain ⟨hq,hl⟩ := List.nodup_cons.mp h
    rw [complete_step β c U P hq,ih hl,ih hl]
    have e : word [pairs N (q,false),pairs N (q,true)] = letter q := by
      simp [word,TargetLocalPairMass.letter]
    rw [word_append,e]
    simp only [density,TargetDistinctPairContacts.word,List.map_cons,List.prod_cons,
      TargetDistinctPairContacts.mark,Complex.ofReal_one,one_smul,sub_mul,one_mul,mul_sub,
      mul_assoc,map_sub]

end
end TargetThinOrders

#print axioms TargetThinOrders.complete_step
#print axioms TargetThinOrders.packed
