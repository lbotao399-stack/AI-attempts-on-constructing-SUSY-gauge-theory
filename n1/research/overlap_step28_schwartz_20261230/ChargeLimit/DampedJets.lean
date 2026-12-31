import ChargeLimit.ExponentialJet

/-! Uniform Schwartz bounds for cut exponentials on an open region
of exponential damping. On its boundary we retain temperate bounds
for the multipliers alone. -/
noncomputable section
open Real Filter SchwartzKernel
open scoped ContDiff Topology SchwartzMap
namespace ChargeLimit.Tubes
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : V → ℂ} {c B R : ℝ}

def Damped (g : V → ℂ) (L : V →L[ℝ] ℂ) (B c : ℝ) : Prop :=
  ∀ x ∈ tsupport g, (L x).re ≤ B - c * ‖x‖

lemma exponential_off (L : V →L[ℝ] ℂ) {x : V} (hx : x ∉ tsupport g) (n : ℕ) :
    iteratedFDeriv ℝ n (fun ξ => g ξ * Complex.exp (L ξ)) x = 0 := by
  apply jet_zero_off
  rw [notMem_tsupport_iff_eventuallyEq] at hx ⊢
  filter_upwards [hx] with y hy
  simp [hy]

theorem uniform_schwartz (hg : Function.HasTemperateGrowth g) (B : ℝ) (hc : 0 < c)
    (hr : 1 ≤ R) (k n : ℕ) :
    ∃ M : ℝ, ∀ L : V →L[ℝ] ℂ, ‖L‖ ≤ R → Damped g L B c →
      ∀ x : V, ‖x‖^k * ‖iteratedFDeriv ℝ n (fun ξ => g ξ * Complex.exp (L ξ)) x‖ ≤ M := by
  obtain ⟨p,C,hC,hg'⟩ := hg.norm_iteratedFDeriv_le_uniform n
  let A := 2^n * C * R^n
  let Q := ((k+p).factorial:ℝ) * exp (B+c) / c^(k+p)
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A*Q,fun L hl hd x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · have hh := exponential_product g hg.1 hg' x L hr hl
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) k)
      hh (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = A * ((1+‖x‖)^(k+p) * exp (L x).re) := by unfold A; rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (polynomial_decay hc (norm_nonneg _) (hd _ hx) _) ha
  · rw [exponential_off L hx,norm_zero,mul_zero]
    unfold Q
    positivity

lemma uniform_temperate (hg : Function.HasTemperateGrowth g) (B : ℝ) (hr : 1 ≤ R) (n : ℕ) :
    ∃ p C, 0 ≤ C ∧ ∀ L : V →L[ℝ] ℂ, ‖L‖ ≤ R → Damped g L B 0 →
      JetBound (fun x => g x * Complex.exp (L x)) n p C := by
  obtain ⟨p,C,hC,hg'⟩ := hg.norm_iteratedFDeriv_le_uniform n
  have hr' : 0 < R := zero_lt_one.trans_le hr
  refine ⟨p,2^n * C * R^n * exp B,by positivity,fun L hl hd j hj x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · have hf : JetBound g j p C := fun i hi => hg' i (hi.trans hj)
    refine (exponential_product g hg.1 hf x L hr hl).trans ?_
    have hh : (L x).re ≤ B := by simpa using hd x hx
    rw [mul_right_comm _ (exp B)]
    gcongr
    · exact one_le_two
  · rw [exponential_off L hx,norm_zero]
    positivity

def dampedTest (hg : Function.HasTemperateGrowth g) (L : V →L[ℝ] ℂ)
    (hd : Damped g L B c) (hc : 0 < c) : 𝓢(V,ℂ) where
  toFun x := g x * Complex.exp (L x)
  smooth' := hg.1.mul L.contDiff.cexp
  decay' k n := by
    obtain ⟨M,hM⟩ := uniform_schwartz hg B hc (le_max_left 1 ‖L‖) k n
    exact ⟨M,hM L (le_max_right _ _) hd⟩

end ChargeLimit.Tubes
