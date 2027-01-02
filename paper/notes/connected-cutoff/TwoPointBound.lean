import TwoPointTerms

/-! # The two-point coefficients admit the original weight and derivative bound -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 18000
namespace Paper.Occupied.TwoPoint
open scoped ContDiff SchwartzMap
noncomputable section

theorem monomial_bound (w m j : ℕ) (p : Fin j → Fin 4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g, jetSize w m (monomial j p g) ≤ A * jetSize w m g := by
  let a (z : Space) := (j.factorial:ℝ)⁻¹ * (∏ i, z (p i))
  let B := a * ⇑cutoff
  have hd : ContDiff ℝ ∞ a := by
    unfold a
    apply contDiff_const.mul
    exact contDiff_prod (f:=fun i : Fin j => fun z : Space => z (p i)) fun i _ => (EuclideanSpace.proj (p i) : Space →L[ℝ] ℝ).contDiff
  have hb : ContDiff ℝ ∞ B := hd.mul cutoff.contDiff
  have hc : HasCompactSupport B := cutoff.hasCompactSupport.mul_left
  have hz (z : Space) (h : cutoff z = 0) : B z = 0 := by simp [B,h]
  choose A hA H using lift_bound B hb hc hz
  let S := Finset.Iic (w,m)
  let K := ∑ q ∈ S, A q.1 q.2
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ => hA q.1 q.2
  refine ⟨K,hK,fun g => ?_⟩
  have h0 : 0 ≤ K * jetSize w m g := mul_nonneg hK (apply_nonneg _ _)
  refine Seminorm.finset_sup_apply_le h0 ?_
  rintro ⟨k,l⟩ h
  refine SchwartzMap.seminorm_le_bound ℂ k l (monomial j p g) h0 ?_
  have he : ⇑(monomial j p g) = fun y => B (diff y) • g (base y) :=
    funext (monomial_apply j p g)
  intro x
  rw [he]
  apply (H k l g x).trans
  have hK' : A k l ≤ K := Finset.single_le_sum (f:=fun q : ℕ × ℕ => A q.1 q.2)
    (fun q _ => hA _ _) h
  refine mul_le_mul hK' ?_ (apply_nonneg _ _) hK
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) ?_
  intro i hi
  exact Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ Space ℂ) (x:=g)
    (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans (Finset.mem_Iic.mp h)))

theorem coefficient_bound {w m : ℕ}
    (T U : 𝓢(Sites,ℂ) →L[ℂ] ℂ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hT : ∀ f, ‖T f‖ ≤ C * jetSize w m f) (hU : ∀ f, ‖U f‖ ≤ D * jetSize w m f)
    (j : ℕ) (p : Fin j → Fin 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g, ‖coefficient T U j p g‖ ≤ M * jetSize w m g := by
  obtain ⟨A,hA,h⟩ := monomial_bound w m j p
  refine ⟨(C+D)*A,by positivity,fun g => ?_⟩
  let f := monomial j p g
  change ‖T f - U f‖ ≤ _
  refine (norm_sub_le _ _).trans ((add_le_add (hT f) (hU f)).trans ?_)
  rw [← add_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h g) (add_nonneg hC hD)

end
end Paper.Occupied.TwoPoint
