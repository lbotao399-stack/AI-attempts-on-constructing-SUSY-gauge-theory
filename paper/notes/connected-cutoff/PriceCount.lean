import PriceAttach
import YM.Extra.WILSON_STARTUP.Face

/-! # Incidence bound for the face factors attached to a support

For each touched site there are six axis pairs and four choices of the
corner. Taking a finite image allows coincident corners on short periods. -/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson

theorem priceAttach_count {n : Side} (D : Support n) :
    (Finset.univ.filter fun p : WilsonStartup.Cell n => ¬ Disjoint (touched p) D).card ≤
      24 * D.card := by
  let S := D ×ˢ (Finset.univ : Finset (PlaqAxes × Bool × Bool))
  let F : Site n × PlaqAxes × Bool × Bool → WilsonStartup.Cell n := fun z =>
    (z.1 - (if z.2.2.2 then (step z.2.1.val.2 : Site n) else 0) -
      (if z.2.2.1 then (step z.2.1.val.1 : Site n) else 0), z.2.1)
  have hs : (Finset.univ.filter fun p : WilsonStartup.Cell n =>
      ¬ Disjoint (touched p) D) ⊆ S.image F := by
    rintro ⟨x,a⟩ hp
    obtain ⟨y,hy,hd⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
    have hm (i j : Bool) : (y,a,i,j) ∈ S :=
      Finset.mem_product.mpr ⟨hd,Finset.mem_univ _⟩
    rw [WilsonStartup.four_visit] at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    apply Finset.mem_image.mpr
    rcases hy with h|h|h|h
    · exact ⟨_,hm false false,by simp [F,h]⟩
    · exact ⟨_,hm true false,by simp [F,h]⟩
    · exact ⟨_,hm true true,by simp [F,h]⟩
    · exact ⟨_,hm false true,by simp [F,h]⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [show S.card = D.card * Fintype.card (PlaqAxes × Bool × Bool) by
    unfold S; rw [Finset.card_product,Finset.card_univ]]
  rw [Fintype.card_prod,Fintype.card_prod,show Fintype.card PlaqAxes = 6 by decide,
    show Fintype.card Bool = 2 by decide]
  exact (Nat.mul_comm D.card 24).le

theorem priceAttach_bound {G : Gauge} {n : Side} {r : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ g : G.El, |r (G.chord g ^ 2)| ≤ Real.exp M)
    (D : Support n) (U : Config G n) :
    ‖priceAttach r D U‖ ≤ Real.exp ((24*M)*D.card) := by
  let S := Finset.univ.filter fun p : WilsonStartup.Cell n => ¬ Disjoint (touched p) D
  have he : priceAttach r D U = ∏ p ∈ S, r (G.chord (faceValue U p) ^ 2) := by
    unfold priceAttach S
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : Disjoint (touched p) D <;> simp [hp]
  have hc : (S.card : ℝ) ≤ 24 * (D.card : ℝ) := by
    exact_mod_cast (show S.card ≤ 24 * D.card from priceAttach_count D)
  rw [he,norm_prod]
  calc
    _ ≤ ∏ _p ∈ S, Real.exp M := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => ?_
      rw [Real.norm_eq_abs]
      exact hr (faceValue U p)
    _ = Real.exp ((S.card : ℝ) * M) := by rw [Finset.prod_const,Real.exp_nat_mul]
    _ ≤ Real.exp ((24*M)*D.card) := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right hc hM).trans_eq (by ring)

end Paper.Occupied
end
