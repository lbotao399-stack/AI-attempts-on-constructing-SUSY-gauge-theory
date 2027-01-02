import WeakAction

/-! A single canonical charge cutoff suffices for bilinears supported
on the closed unit ball. In the target convention radius index four
has spatial plateau five and time support in [-2,2]. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section

theorem charge_ball_spacelike (R : ℕ) (hR : 4 ≤ R)
    (x : Space) (hx : x ∈ tsupport (chargeSequence R - chargeSequence 4 : 𝓢(Space,ℂ)))
    (a : Space) (ha : ‖a‖ ≤ 1) : lorentzForm (x-a) (x-a) < 0 := by
  have ht : |x 3| ≤ 2 := by
    rcases tsupport_sub (chargeSequence R) (chargeSequence 4) hx with h|h
    · exact (chargeSequence_support R h).1
    · exact (chargeSequence_support 4 h).1
  have he : tsupport (chargeSequence R - chargeSequence 4 : 𝓢(Space,ℂ)) ⊆
      {z : Space | ∃ i : Fin 3, 5 ≤ |z i.castSucc|} := by
    refine closure_minimal (fun z hz => ?_) ?_
    · change ∃ i : Fin 3, 5 ≤ |z i.castSucc|
      by_contra! hlt
      have hr : 4 ≤ (R:ℝ) := by exact_mod_cast hR
      change chargeSequence R z - chargeSequence 4 z ≠ 0 at hz
      exact hz (by rw [chargeSequence_plateau R z (fun i => by linarith [hlt i]),
        chargeSequence_plateau 4 z (fun i => by push_cast; linarith [hlt i]),sub_self])
    · rw [Set.setOf_exists]
      exact isClosed_iUnion_of_finite fun i =>
        isClosed_le continuous_const
          (EuclideanSpace.proj i.castSucc : Space →L[ℝ] ℝ).continuous.abs
  obtain ⟨i,hi⟩ := he hx
  have hb (j : Fin 4) : |a j| ≤ 1 := (PiLp.norm_apply_le a j).trans ha
  have htime : |x 3-a 3| ≤ 3 := (abs_sub _ _).trans (by linarith [hb 3])
  have hspace : 4 ≤ |x i.castSucc-a i.castSucc| := by
    have hh := abs_add_le (x i.castSucc-a i.castSucc) (a i.castSucc)
    rw [sub_add_cancel] at hh
    linarith [hb i.castSucc]
  have hp : (x 3-a 3)^2 < (x i.castSucc - a i.castSucc)^2 :=
    sq_lt_sq.mpr (by linarith)
  change lorentzForm (fun j => x j-a j) (fun j => x j-a j) < 0
  simp [lorentzForm,Fin.sum_univ_four,metric]
  have hh : (x 3-a 3)^2 < ∑ j : Fin 3, (x j.castSucc - a j.castSucc)^2 :=
    lt_of_lt_of_le hp (Finset.single_le_sum (f:=fun j : Fin 3 => (x j.castSucc-a j.castSucc)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  rw [Fin.sum_univ_three] at hh
  change (x 3-a 3)^2 < (x 0-a 0)^2 + (x 1-a 1)^2 + (x 2-a 2)^2 at hh
  linarith only [hh]

variable {T : QuantumTheory}
namespace IsWightman

theorem actionDefect_radius_four (hw : IsWightman T)
    {f : 𝓢(Space,ℂ)} (hf : ∀ a ∈ tsupport f, ‖a‖ ≤ 1)
    (z y w : ℂ) (α : Fin 2) (u : Bool) (R : ℕ) (hR : 4 ≤ R) :
    T.actionDefect z y w α u f (chargeSequence R) =
      T.actionDefect z y w α u f (chargeSequence 4) :=
  hw.actionDefect_local _ _ _ _ _ _ _ _ fun x hx a ha =>
    charge_ball_spacelike R hR x hx a (hf a ha)

theorem spinor_identity : spinor 1 = 1 := by
  have hI : (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).val = 1 := rfl
  simp only [spinor,inv_one,hI,Matrix.conjTranspose_one,
    Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem covariance_identity (l m : Field) : covariance 1 l m = if l = m then 1 else 0 := by
  cases l <;> cases m <;>
    simp [covariance,lorentz_identity,spinor_identity,Matrix.one_apply,ite_and,eq_comm]
  split_ifs <;> simp_all

end IsWightman
end
end Paper
