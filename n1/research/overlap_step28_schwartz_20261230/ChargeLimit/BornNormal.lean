import ChargeLimit.BornFormula
import ChargeLimit.BornRotate

/-! The recovered numbers give an actual charged law with a positive
real transformation coefficient and all original lattice limits. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}
variable {D E : Data} {L K : Regulators}
variable {q : 𝓢(Points 2,ℂ)}

theorem rephase (h : ChargedLaw L z y w Interacting) :
    ChargedLaw L (phase w * z) (phase w * y) (‖w‖:ℂ) Interacting := by
  obtain ⟨S,_,P,U,hs,hb,hc⟩ := h
  refine ⟨S,inferInstance,P,U,hs,hb,fun s => ⟨⟨(hc s).1.1,?_⟩,(hc s).2⟩⟩
  obtain ⟨a,hz,hy,hw⟩ := (hc s).1.2
  have hn : w ≠ 0 := hw ▸ a.w_ne
  refine ⟨rotate a _ (phase_conj hn),?_,?_,?_⟩
  · exact congrArg (phase w * ·) hz
  · exact congrArg (phase w * ·) hy
  exact (congrArg (phase w * ·) hw).trans (phase_mul hn)

lemma action_ne (h : Observed D M z y w) (hq : Witness D q) (hw : w ≠ 0)
    {hf : f ∈ supported n} (hp : weight2 D α hf ≠ 0) :
    current3 D q α hf ≠ 0 :=
  right_ne_zero_of_mul ((h.relation hq α hf).trans_ne (mul_ne_zero hw hp))

theorem Observed.leading (h : Observed D M z y w) (hq : Witness D q) (hw : w ≠ 0)
    {hf : f ∈ supported n} (hp : weight2 D α hf ≠ 0) :
    Born.leading D q α hf = Ordered.phase w * z := by
  rw [Born.leading,h.magnitude hp,div_eq_iff (action_ne h hq hw hp),mul_assoc,
    h.relation hq α hf,← mul_assoc,phase_mul hw]

theorem reconstruct (h : ChargedLaw L z y w Interacting) (hq : Witness L.table q)
    {hf : f ∈ supported n} (hp : weight2 L.table α hf ≠ 0) :
    0 < magnitude L.table α hf ∧ current3 L.table q α hf ≠ 0 ∧
    ChargedLaw L (leading L.table q α hf)
      (leading L.table q α hf * ratio L.table q) (magnitude L.table α hf) Interacting := by
  have hw := law_nonzero h
  obtain ⟨M,hm⟩ := observe h
  rw [hm.magnitude hp,hm.leading hq hw hp,mul_assoc,← (hm.ratio hq).2]
  exact ⟨norm_pos_iff.mpr hw,action_ne hm hq hw hp,rephase h⟩

end ChargeLimit.Born
