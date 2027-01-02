import SelectedSector.ScalarPair
import SelectedSector.ThreeColors

/-! A scalar contact before the sum over sites. Keep the derivative
slots and the physical powers of the spacing in the statement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Ordered GoT
open ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

def contactSpace (n : ℕ) [NeZero n] (a : ℝ) : Submodule ℂ Raw where
  carrier := {P | ∃ c : ℂ, ∀ (U : Config n) (x : Site n),
    contacts n (polyAt a U x P) = c • (1 : Obs n)}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro P Q ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,fun U x => by rw [map_add,map_add,hc,hd,add_smul]⟩
  smul_mem' := by
    rintro c P ⟨d,hd⟩
    exact ⟨c*d,fun U x => by rw [map_smul,map_smul,hd,smul_smul]⟩

theorem contactSpace_pair (a : ℝ) (p q : Factor)
    (h : ∃ c : ℂ, ∀ (U : Config n) (x : Site n),
      contacts n (factorAt U x p * factorAt U x q) = c • (1 : Obs n)) :
    MassLift.four (word [p,q]) ∈ contactSpace n a := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨u,j⟩ := p
  obtain ⟨v,k⟩ := q
  rw [MassLift.equal_color]
  split
  · apply Submodule.smul_mem
    refine ⟨((a ^ (-(u.weight : ℝ)/2) : ℝ) : ℂ) * ((a ^ (-(v.weight : ℝ)/2) : ℝ) : ℂ) * c,
      fun U x => ?_⟩
    simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      polyAt,map_mul,FreeAlgebra.lift_ι_apply,smul_mul_smul_comm,map_smul,hc,smul_smul]
  · exact zero_mem _

theorem contactSpace_of_four (a : ℝ) (m : ℕ) (hm : m ≤ 11)
    (pair : ∀ p q : Factor, p.1.weight + q.1.weight ≤ m →
      MassLift.four (word [p,q]) ∈ contactSpace n a)
    (triple : ∀ p q r : Factor, p.1.weight + q.1.weight + r.1.weight ≤ m →
      MassLift.four (word [p,q,r]) ∈ contactSpace n a) :
    polyDim m ≤ contactSpace n a := by
  intro P hP
  have hf : MassLift.four P ∈ contactSpace n a := by
    have h := hP.1
    clear hP
    induction h using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ hi hj => rw [map_add]; exact add_mem hi hj
    | smul c _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ c hi
    | mem _ h =>
      obtain ⟨w,hw,he,rfl⟩ := h
      match w,hw,he with
      | [(u,j)],_,_ => rw [MassLift.four_singleton]; exact zero_mem _
      | [p,q],_,he =>
        apply pair
        simpa [LatticeGap.wordWeight] using he
      | [p,q,r],_,he =>
        apply triple
        simpa [LatticeGap.wordWeight,add_assoc] using he
      | p::q::r::s::t,_,he =>
        have hp := p.1.three_le
        have hq := q.1.three_le
        have hr := r.1.three_le
        have hs := s.1.three_le
        change p.1.weight + (q.1.weight + (r.1.weight + (s.1.weight + LatticeGap.wordWeight t))) ≤ m at he
        omega
  rw [MassLift.four_invariant hP] at hf
  simpa only [inv_smul_smul₀ (by norm_num : (4:ℂ) ≠ 0)] using
    Submodule.smul_mem (contactSpace n a) (4:ℂ)⁻¹ hf

theorem contactSpace_nine (hn : 2 ≤ n) (a : ℝ) : polyDim 9 ≤ contactSpace n a := by
  apply contactSpace_of_four a 9 (by decide)
  · exact fun p q hw => contactSpace_pair a p q (contact_factors hn p q hw)
  · rintro ⟨u,j⟩ ⟨v,k⟩ ⟨w,l⟩ hw
    have hu := u.three_le
    have hv := v.three_le
    have hw' := w.three_le
    change u.weight + v.weight + w.weight ≤ 9 at hw
    obtain ⟨α,rfl⟩ := MassLift.minimal u (by omega)
    obtain ⟨β,rfl⟩ := MassLift.minimal v (by omega)
    obtain ⟨γ,rfl⟩ := MassLift.minimal w (by omega)
    exact ⟨0,fun U x => by rw [contact_cubic,zero_smul]⟩

#print axioms XuGap.SelectedSector.contactSpace
#print axioms XuGap.SelectedSector.contactSpace_pair
#print axioms XuGap.SelectedSector.contactSpace_of_four
#print axioms XuGap.SelectedSector.contactSpace_nine
end XuGap.SelectedSector
