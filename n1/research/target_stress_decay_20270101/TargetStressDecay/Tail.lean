import TargetStressDecay.Invariant

/-! Obtain the heat tail from the original symbol estimate. The cutoff below E is auxiliary and is removed from the left. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)

theorem cone_heat {κ : ℝ → GoT.Test} (g : Recon.IsHeat κ)
    {r : ℝ} (p : 0 < r) (q : E4) (hq : q ∈ forwardCone) :
    ‖symbol (κ r) q‖ = Real.exp (-(r*q 0)) := by
  obtain ⟨β,t,h⟩ := g
  rw [h r p q,t q hq, one_mul, Complex.norm_exp]
  simp

theorem heat_bound (sp : U.SpectrumIn forwardCone) {κ : ℝ → GoT.Test}
    (g : Recon.IsHeat κ) {r : ℝ} (p : 0 < r) : ‖smear U (κ r)‖ ≤ 1 := by
  refine (smear U _).opNorm_le_bound zero_le_one
    (Proof.SymbolBound H U _ isClosed_forwardCone sp _ 1 ?_)
  intro q h
  rw [cone_heat g p q h]
  have t := (abs_nonneg _).trans (abs_le_of_cone h 0)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.le t))

theorem removed {κ : ℝ → GoT.Test} (g : Recon.IsHeat κ)
    {r : ℝ} (p : 0 < r) {E : ℝ} (f : GoT.Test)
    (k : ∀ᶠ x in 𝓝ˢ (forwardCone ∩ {x | x 0 ≤ E}), symbol f x = 1)
    (t : ∀ x, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ symbol f x = s)
    (q : E4) (h : q ∈ forwardCone) :
    ‖symbol (κ r - conv f (κ r)) q‖ ≤ Real.exp (-(r*E)) := by
  rw [symbol_sub, symbol_conv, ← one_sub_mul]
  by_cases u : q 0 ≤ E
  · rw [k.self_of_nhdsSet q ⟨h,u⟩, sub_self,zero_mul, norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨s,a,b,d⟩ := t q
  rw [d,norm_mul,cone_heat g p _ h]
  have c : ‖(1:ℂ) - s‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  exact (mul_le_of_le_one_left (Real.exp_pos _).le c).trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (not_le.mp u).le p.le)))

theorem below (sp : U.SpectrumIn forwardCone) {κ : ℝ → GoT.Test}
    (g : Recon.IsHeat κ) {r : ℝ} (p : 0 < r) {E E' : ℝ} (s : E' < E) :
    ‖smear U (κ r) - band U E * smear U (κ r)‖ ≤ Real.exp (-(r*E')) := by
  obtain ⟨f,_,u,k,t⟩ := exists_low_cutoff s
  refine (smear U (κ r) - band U E * smear U (κ r)).opNorm_le_bound (Real.exp_pos _).le ?_
  intro v
  rw [sub_apply,mul_apply_eq_comp]
  have h : ‖smear U (κ r - conv f (κ r)) v‖ ≤ Real.exp (-(r*E')) * ‖v‖ :=
    Proof.SymbolBound H U _ isClosed_forwardCone sp (κ r - conv f (κ r)) _
      (removed g p f k t) v
  rw [smear_sub,smear_conv] at h
  exact (closest U E _ _ (Energy.smear_mem_low_of U f u (smear U (κ r) v))).trans h

theorem heat_tail (sp : U.SpectrumIn forwardCone) {κ : ℝ → GoT.Test}
    (g : Recon.IsHeat κ) {r : ℝ} (p : 0 < r) (E : ℝ) :
    ‖smear U (κ r) - band U E * smear U (κ r)‖ ≤ Real.exp (-(r*E)) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-(r*x))) (𝓝[<] E) (𝓝 (Real.exp (-(r*E)))) :=
    (show Continuous (fun x : ℝ => Real.exp (-(r*x))) by fun_prop).continuousWithinAt
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact below U sp g p hx

end
end TargetStressDecay

#print axioms TargetStressDecay.cone_heat
#print axioms TargetStressDecay.heat_bound
#print axioms TargetStressDecay.removed
#print axioms TargetStressDecay.below
#print axioms TargetStressDecay.heat_tail
