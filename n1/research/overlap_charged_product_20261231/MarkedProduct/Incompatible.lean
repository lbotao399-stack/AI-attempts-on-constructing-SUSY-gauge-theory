import MarkedProduct.Power
import MarkedProduct.Oscillation

/-! An invalid use of a simultaneous sequence. Even the same sequence at each layer can hide the drift when the cut is not rescaled through the layers. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def One (_ : ℕ) : ℝ := 1

theorem compatible_ends (q N : ℕ) (p : q ≤ N) : Joint One One q N := by
  have y : ∀ s, Placement One One s N := fun s =>
    ⟨1,1,rfl,by norm_num,by norm_num⟩
  exact ⟨p,fun _ _ => one_ne_zero,y 0,y q⟩

theorem sampled_loop (q : ℕ) :
    Track len 1 1 1 q ∧ Joint One One q q ∧
    (∀ j ≤ q, ∀ d : ℝ, |oscillation j d - 1 * Real.log (1/d)| ≤ 1/2) ∧
    Tendsto (delta 0) atTop (𝓝[>] (0:ℝ)) ∧
    (∀ j < q, ∀ n, oscillation (j+1) (delta 0 n) -
      oscillation j (Real.exp 1 * delta 0 n) = 0) ∧
    (∀ j < q, remainder len One (fun _ => 0) (fun _ => 0) j = 0) ∧
    first One q = 1 := by
  refine ⟨⟨one_pos,one_pos,zero_le_one,fun _ _ => by simp,fun _ _ => by simp,?_⟩,
    compatible_ends q q le_rfl,fun j _ => within_half j,to_cut 0,fun j _ => even_cut j,
    fun _ _ => by simp [remainder,One], by simp [first,One]⟩
  intro j _
  rw [len_step,add_sub_cancel_left,abs_one]

theorem no_power (c γ : ℝ) (p : 0 < c) (t : 0 < γ) :
    ∀ᶠ q : ℕ in atTop, |first One q| < c * (len q)^γ := by
  have a : Tendsto len atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ len n from
      le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have e := ((tendsto_rpow_atTop t).comp a).const_mul_atTop p
  simpa only [first,One,Finset.prod_const_one,abs_one, comp_apply] using e.eventually (eventually_gt_atTop 1)

end MarkedProduct

#print axioms MarkedProduct.compatible_ends
#print axioms MarkedProduct.sampled_loop
#print axioms MarkedProduct.no_power
