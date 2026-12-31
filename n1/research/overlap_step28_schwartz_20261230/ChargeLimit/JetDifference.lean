import ChargeLimit.JetDissipation

/-! Two successive losses over intervals of length δ.
No derivatives at the endpoint zero are required. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Jets
variable {s t r c M δ : ℝ} {f g u v : ℝ → ℝ} {n m : ℕ}

lemma drop (hf : ∀ r, 0 < r → 0 ≤ f r)
    (hd : ∀ r, 0 < r → HasDerivAt f (-g r) r)
    (hvu : ∀ r, 0 < r → u r ≤ g r)
    (hu : AntitoneOn u (Ioi 0)) (ht : 0 < t) (hδ : 0 < δ) :
    δ * u (t+δ) ≤ f t := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f (fun x => -g x)
    (lt_add_of_pos_right t hδ)
    (fun x hx => (hd x (ht.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (ht.trans hx.1))
  have hz' := ht.trans hz.1
  have ht' := hz'.trans hz.2
  have hw := (hu hz' ht' hz.2.le).trans (hvu z hz')
  rw [add_sub_cancel_left,eq_div_iff hδ.ne'] at e
  linarith only [e,hf _ ht',mul_le_mul_of_nonneg_left hw hδ.le]

theorem second_difference (hf : ∀ r, 0 < r → 0 ≤ f r)
    (hd : ∀ r, 0 < r → HasDerivAt f (-g r) r)
    (hg : ∀ r, 0 < r → 0 ≤ g r)
    (he : ∀ r, 0 < r → HasDerivAt g (-v r) r)
    (hvu : ∀ r, 0 < r → u r ≤ v r)
    (hu : AntitoneOn u (Ioi 0)) (hn : ∀ r, 0 < r → 0 ≤ u r)
    (ht : 0 < t) (hδ : 0 < δ) :
    δ^2 * u (t+δ+δ) ≤ f t := by
  have hmono := decreasing he (fun x hx => neg_nonpos.mpr ((hn x hx).trans (hvu x hx)))
  rw [sq,mul_assoc]
  apply le_trans _ (drop hf hd (fun _ _ => le_rfl) hmono ht hδ)
  exact mul_le_mul_of_nonneg_left (drop hg he hvu hu (add_pos ht hδ) hδ) hδ.le

end ChargeLimit.Heat.Jets
