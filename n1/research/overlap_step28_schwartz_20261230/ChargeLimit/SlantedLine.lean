import ChargeLimit.WordGradient
import ChargeLimit.WordEvolution

/-! Slanted Euclidean lines in the interior of the tube. The
slope comparison is one-sided, including the limiting null ray. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Physical

lemma tick_mul (r t : ℝ) : tick (r*t) = r • tick t := by
  funext μ
  by_cases h : μ = 3 <;> simp [tick,atTime,h,Complex.real_smul,mul_assoc]

lemma locate_smul (r : ℝ) (a : Three) : locate (r • a) = r • locate a := by
  funext μ
  cases μ using Fin.lastCases with
  | last =>
    change locate (r • a) 3 = _
    simp [locate,Fin.last]
  | cast i => simp [locate,Complex.real_smul]

lemma locate_add (a b : Three) : locate (a+b) = locate a + locate b := by
  funext μ
  change ((point (a.ofLp+b.ofLp) μ : ℝ) : ℂ) = _
  rw [point_add]
  simp [locate]

lemma slope_comparison {f g : ℝ → ℂ} {d z : ℂ} (hf : HasDerivAt f d 0)
    (hg : HasDerivAt g z 0) (he : f 0 = g 0)
    (hb : ∀ r : ℝ, 0 < r → ‖f r - g r‖ ≤ (g 0).re - (g r).re) :
    ‖d-z‖ ≤ -z.re := by
  have hr : HasDerivAt (fun r => (g r).re) z.re 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt 0 hg
  apply le_of_tendsto_of_tendsto (hf.sub hg).tendsto_slope_zero_right.norm
    hr.tendsto_slope_zero_right.neg
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  change ‖r⁻¹ • ((f (0+r)-g (0+r))-(f 0-g 0))‖ ≤
    -(r⁻¹ • ((g (0+r)).re - (g 0).re))
  rw [he,sub_self,sub_zero,zero_add,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    smul_eq_mul,← mul_neg,neg_sub]
  exact mul_le_mul_of_nonneg_left (hb r hr) (inv_pos.mpr hr).le

def slant (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (x : D)
    (s : ℝ) (a : Three) (r : ℝ) := G x (S (t+r*s) (r • a) x)

/-- A single linear functional gives all spatial and temporal first variations. -/
def FirstOrder (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (x : D)
    (L : Four →L[ℝ] ℂ) : Prop :=
  ∀ s a, HasDerivAt (slant G S t x s a) (L (tick s + locate a)) 0

lemma line_derivative {F : Four → ℂ} {L : Four →L[ℝ] ℂ} {z : Four}
    (hd : HasFDerivAt F L z) (b : Four) :
    HasDerivAt (fun r : ℝ => F (z + r • b)) (L b) 0 := by
  have hl : HasDerivAt (fun r : ℝ => z + r • b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add z
  have ha : HasFDerivAt F L (z + (0 : ℝ) • b) := by simpa
  exact ha.comp_hasDerivAt 0 hl

end ChargeLimit.Heat
