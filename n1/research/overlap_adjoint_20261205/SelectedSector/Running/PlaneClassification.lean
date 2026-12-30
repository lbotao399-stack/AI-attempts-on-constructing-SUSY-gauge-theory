import SelectedSector.PlaneDiagonal

/-! Signed lattice symmetry on the ordinary moment. For the proper
subgroup a complementary pair survives with its orientation sign.
Any one axis reversal kills that single remaining coefficient. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open Equiv
variable {M : (Fin 4 → Fin 4) → ℝ}

theorem single_flip_zero (w : Fin 4 → Fin 4)
    (hi : w 0 < w 1) (hj : w 2 < w 3)
    (hd : ¬ (w 0 = w 2 ∧ w 1 = w 3))
    (hf : ∀ r, M w = ((∏ i, axisFlip r (w i) : ℤˣ) : ℤ) * M w) :
    M w = 0 := by
  have h : (w 2 ≠ w 0 ∧ w 3 ≠ w 0) ∨ (w 2 ≠ w 1 ∧ w 3 ≠ w 1) := by omega
  rcases h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · have e := hf (w 0)
    simp [Fin.prod_univ_four,axisFlip,hi.ne',h₀,h₁] at e
    linarith
  · have e := hf (w 1)
    simp [Fin.prod_univ_four,axisFlip,hi.ne,h₀,h₁] at e
    linarith

theorem properMoment.complement (h : properMoment M) (w : Fin 4 → Fin 4)
    (hw : Function.Bijective w) : M w = volumePair w * M id := by
  let p := Equiv.ofBijective w hw
  let s (i : Fin 4) := if i = 0 then Perm.sign p else 1
  have hs : (∏ i, s i) = Perm.sign p := by simp [s]
  have he := h p s hs id
  change M p = ((∏ i, s i : ℤˣ) : ℤ) * M id at he
  rw [hs,←volumePair.perm] at he
  exact he

theorem properMoment.classify (h : properMoment M) (w : Fin 4 → Fin 4)
    (hi : w 0 < w 1) (hj : w 2 < w 3) :
    M w = (if w 0 = w 2 ∧ w 1 = w 3 then M ![0,1,0,1] else 0) + volumePair w * M id := by
  split_ifs with hd
  · have hn : ¬ Function.Bijective w := fun hb => (by decide : (0:Fin 4) ≠ 2) (hb.1 hd.1)
    rw [volumePair,dif_neg hn,zero_mul,add_zero,h.diagonal w hi hd.1 hd.2]
  rw [zero_add]
  by_cases hw : Function.Bijective w
  · exact h.complement w hw
  rw [volumePair,dif_neg hw,zero_mul]
  exact single_flip_zero w hi hj hd (h.unsupported w hw)

theorem properMoment.isotropic (h : properMoment M) (hf : reflectedMoment M)
    (w : Fin 4 → Fin 4) (hi : w 0 < w 1) (hj : w 2 < w 3) :
    M w = if w 0 = w 2 ∧ w 1 = w 3 then M ![0,1,0,1] else 0 := by
  have he := hf 0 id
  simp only [id_eq,flip_product] at he
  norm_num at he
  rw [h.classify w hi hj,show M id = 0 by linarith,mul_zero,add_zero]

#print axioms XuGap.SelectedSector.single_flip_zero
#print axioms XuGap.SelectedSector.properMoment.complement
#print axioms XuGap.SelectedSector.properMoment.classify
#print axioms XuGap.SelectedSector.properMoment.isotropic
end XuGap.SelectedSector
