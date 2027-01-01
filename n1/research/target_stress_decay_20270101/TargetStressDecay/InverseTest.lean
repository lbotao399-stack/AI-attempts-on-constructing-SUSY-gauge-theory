import TargetStressDecay.PhysicalHeat

/-! Invert the heat symbol on a bounded energy window with a compact spectral test. Off the cone the multiplier need not equal an inverse. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H
open scoped ContDiff

theorem cutoff_inverse_at {s : ℝ} (pos : 0 < s) {E W : ℝ} (gap : E < W) :
    ∃ f g : GoT.Test,
      (∀ᶠ x in 𝓝ˢ (forwardCone ∩ {x | x 0 ≤ E}), symbol f x = 1) ∧
      (∀ x, symbol g x = symbol f x * Complex.exp (s * x 0 : ℝ)) ∧
      ∀ x, ‖symbol g x‖ ≤ Real.exp (s * W) := by
  obtain ⟨f,u,d,k,t⟩ := exists_low_cutoff gap
  let A : E4 → ℂ := fun x => Complex.exp (s * x 0 : ℝ)
  have c : HasCompactSupport (symbol f * A) := u.mul_right
  have z : ContDiff ℝ ∞ (symbol f * A) := by
    rw [← coe_sym]
    have co : ContDiff ℝ ∞ (fun x : E4 => Real.exp (s*x 0)) := by fun_prop
    have ca : ContDiff ℝ ∞ A := by
      have eq : A = Complex.ofRealCLM ∘ (fun x : E4 => Real.exp (s*x 0)) := by
        ext x : 1
        exact (Complex.ofReal_exp _).symm
      rw [eq]
      exact Complex.ofRealCLM.contDiff.comp co
    exact (sym f).smooth'.mul ca
  let g := ofSym (c.toSchwartzMap z)
  have eq : ∀ x, symbol g x = symbol f x * A x := by
    intro x
    unfold g
    rw [symbol_ofSym]
    rfl
  refine ⟨f,g,k,eq,fun x => ?_⟩
  rw [eq]
  by_cases h : symbol f x = 0
  · rw [h,zero_mul,norm_zero]
    exact (Real.exp_pos _).le
  have q : x 0 < W := d (subset_tsupport (symbol f) h)
  obtain ⟨r,a,b,m⟩ := t x
  rw [m,norm_mul,Complex.norm_real,Real.norm_of_nonneg a]
  refine (mul_le_of_le_one_left (norm_nonneg _) b).trans ?_
  unfold A
  rw [Complex.norm_exp,Complex.ofReal_re]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left q.le pos.le)

theorem cutoff_inverse {s : ℝ} (pos : 0 < s) (E : ℝ) :
    ∃ f g : GoT.Test,
      (∀ᶠ x in 𝓝ˢ (forwardCone ∩ {x | x 0 ≤ E}), symbol f x = 1) ∧
      (∀ x, symbol g x = symbol f x * Complex.exp (s * x 0 : ℝ)) ∧
      ∀ x, ‖symbol g x‖ ≤ Real.exp (s * (E+1)) := cutoff_inverse_at pos (by linarith)

theorem inverse_symbol (hκ : Recon.IsHeat κ) {s : ℝ} (p : 0 < s)
    {f g : GoT.Test} (e : ∀ x, symbol g x = symbol f x * Complex.exp (s * x 0 : ℝ))
    (x : E4) (h : x ∈ forwardCone) : symbol (conv g (κ s)) x = symbol f x := by
  obtain ⟨β,t,a⟩ := hκ
  rw [symbol_conv, e, a s p x, t x h, one_mul, mul_assoc, ← Complex.exp_add,
    add_neg_cancel,Complex.exp_zero,mul_one]

end
end TargetStressDecay

#print axioms TargetStressDecay.cutoff_inverse_at
#print axioms TargetStressDecay.cutoff_inverse
#print axioms TargetStressDecay.inverse_symbol
