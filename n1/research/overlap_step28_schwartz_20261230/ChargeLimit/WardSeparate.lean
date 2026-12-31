import ChargeLimit.WardCentered

/-! Compact, strictly ordered product tests admit a separating
plane. This includes a zero factor and uses closed supports. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}

lemma joint_support {x y : X} (hx : x ∈ tsupport f) (hy : y ∈ tsupport g) :
    ![x,y] ∈ tsupport (packetTest (twoSlots f g)) := by
  let p : X × X → Points 2 := fun w => ![w.1,w.2]
  have hp : Continuous p := continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst
    exact continuous_snd
  have hw : (x,y) ∈ closure (Function.support f ×ˢ Function.support g) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  refine closure_minimal (t:=p ⁻¹' tsupport (packetTest (twoSlots f g))) ?_
    ((isClosed_tsupport _).preimage hp) hw
  intro w h
  refine subset_tsupport _ ?_
  change (∏ i, twoSlots f g i (p w i)) ≠ 0
  rw [Fin.prod_univ_two]
  exact mul_ne_zero h.1 h.2

lemma separate (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (ho : TimeOrdered (packetTest (twoSlots f g))) :
    ∃ t, Late t f ∧ Early t g := by
  have hc : Continuous (fun x : X => x 3) := by fun_prop
  by_cases he : (tsupport f).Nonempty
  · obtain ⟨x,hx,hm⟩ := hf.isCompact.exists_isMinOn he hc.continuousOn
    by_cases hj : (tsupport g).Nonempty
    · obtain ⟨y,hy,hn⟩ := hg.isCompact.exists_isMaxOn hj hc.continuousOn
      have hl : y 3 < x 3 := ho.2 (joint_support hx hy) 0 1 (by decide : (0 : Fin 2) < 1)
      obtain ⟨t,ht,ht'⟩ := exists_between hl
      exact ⟨t,⟨hf,fun _ hv => ht'.trans_le (hm hv)⟩,hg,fun _ hw => (hn hw).trans_lt ht⟩
    exact ⟨x 3 - 1,⟨hf,fun _ hv => (sub_one_lt _).trans_le (hm hv)⟩,
      hg,fun _ hw => (hj ⟨_,hw⟩).elim⟩
  by_cases hj : (tsupport g).Nonempty
  · obtain ⟨y,_,hn⟩ := hg.isCompact.exists_isMaxOn hj hc.continuousOn
    exact ⟨y 3 + 1,⟨hf,fun _ hv => (he ⟨_,hv⟩).elim⟩,hg,
      fun _ hw => (hn hw).trans_lt (lt_add_one _)⟩
  exact ⟨0,⟨hf,fun _ hv => (he ⟨_,hv⟩).elim⟩,hg,fun _ hw => (hj ⟨_,hw⟩).elim⟩

end ChargeLimit.LatticeWard
