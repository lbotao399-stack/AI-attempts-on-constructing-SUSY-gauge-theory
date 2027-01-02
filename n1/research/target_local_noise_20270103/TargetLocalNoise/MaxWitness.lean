import TargetLocalNoise.Variation

/-! The two polynomial bounds can use different sample-dependent coordinates. One may always take the larger absolute coordinate for their product. -/

namespace TargetLocalNoise
noncomputable section
variable {Ω I : Type*} {G : I → Ω → ℝ} {B V K : Ω → ℝ}
def priceJoint (R D : ℝ) : ℝ := R*D*(1+D)^5

theorem loss_row {k d x r a : ℝ} {p q : ℕ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hk : 0 ≤ k) (_ha : 0 ≤ a)
    (hx : 1 ≤ x) (he : a ≤ r*x^p) (hf : k ≤ d*x^q) :
    a * loss k ≤ priceJoint r d * x^(p+6*q) := by
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hw : 1 + k ≤ (1+d)*x^q := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hx) hf
  unfold loss
  calc
    _ ≤ (r*x^p) * (d*x^q * ((1+d)*x^q)^5) := by gcongr
    _ = _ := by
      unfold priceJoint
      rw [mul_pow, pow_add, mul_comm 6 q, pow_mul]
      ring

theorem combined {w : Ω} {p q : ℕ} {R D : ℝ}
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hb : 0 ≤ B w) (hv : 0 ≤ V w) (hk : 0 ≤ K w)
    {i j : I} (he : B w + V w ≤ R*(1+|G i w|)^p)
    (hf : K w ≤ D*(1+|G j w|)^q) :
    ∃ l, 0 ≤ joint B V K w ∧ joint B V K w ≤ priceJoint R D * (1+|G l w|)^(p+6*q) := by
  have h0 : 0 ≤ joint B V K w := mul_nonneg (add_nonneg hb hv) (loss_pos hk)
  rcases le_total |G i w| |G j w| with h|h
  · exact ⟨j,h0,loss_row hr hd hk (add_nonneg hb hv) (le_add_of_nonneg_right (abs_nonneg _))
      (he.trans (by gcongr)) hf⟩
  · exact ⟨i,h0,loss_row hr hd hk (add_nonneg hb hv) (le_add_of_nonneg_right (abs_nonneg _))
      he (hf.trans (by gcongr))⟩

end
end TargetLocalNoise

#print axioms TargetLocalNoise.priceJoint
#print axioms TargetLocalNoise.loss_row
#print axioms TargetLocalNoise.combined
