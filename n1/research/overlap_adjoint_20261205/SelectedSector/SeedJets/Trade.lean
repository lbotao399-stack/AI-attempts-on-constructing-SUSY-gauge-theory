import SeedJets.PerSeed

/-! Trade a fixed derivative cost against the centre price while preserving the original local domination and every Gaussian energy power. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open KernelJets Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {u : E}
    {ι : Type} [Fintype ι] {domain : Set (ι → ℝ)}
    {D B a : ℝ} {f : domain → E → ℂ} {P Q : domain → ℝ}

theorem trade (v : Variation N u D P f) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hd : D ≤ Real.exp a*B) (hq : ∀ z, Real.exp (N*a)*P z ≤ Q z) :
    Variation N u B Q f := by
  have h (z : domain) : P z ≤ Q z := (le_mul_of_one_le_left (v.pos z)
    (Real.one_le_exp (by positivity))).trans (hq z)
  refine ⟨hB,fun z => (v.pos z).trans (h z),v.measured,fun z => ?_,fun ε hε => ?_⟩
  · have he := (energy_pos z.val).le
    refine ⟨(v.atCenter z).1,fun k hk => ((v.atCenter z).2 k hk).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg v.rate he)
      (mul_le_mul_of_nonneg_right hd he) k) (v.pos z)).trans ?_
    rw [mul_assoc, mul_pow (Real.exp a),← Real.exp_nat_mul,mul_comm (Real.exp _),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ha))
      (v.pos z)).trans (hq z)) (by positivity)
  obtain ⟨A,L,hA,hL,ht⟩ := v.near ε hε
  refine ⟨A,L,hA,hL,?_⟩
  filter_upwards [ht] with w hw z
  have he := (energy_pos z.val).le
  exact (hw z).enlarge (by positivity) le_rfl
    (mul_nonneg (mul_nonneg hL (v.pos z)) (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h z) hL) (Real.exp_nonneg _))

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.trade
