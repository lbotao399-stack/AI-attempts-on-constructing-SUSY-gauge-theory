import ChargeLimit.Balance

/-! Continuity of noncompact families of tests. Adapt the compact-ball
argument of SchwartzKernel.Basic, replacing its common support hypothesis
by one additional degree of decay, locally uniform in the parameter. -/
noncomputable section
open Filter Metric
open scoped ContDiff Topology SchwartzMap
namespace ChargeLimit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jetAt (n : ℕ) (f : 𝓢(E,ℂ)) (x : E) := iteratedFDeriv ℝ n f x

lemma jetAt_sub (n : ℕ) (u v : 𝓢(E,ℂ)) (x : E) :
    jetAt n (u-v) x = jetAt n u x - jetAt n v x := by
  unfold jetAt
  rw [sub_eq_add_neg,sub_eq_add_neg]
  have he : (⇑(u + -v) : E → ℂ) = (u : E → ℂ) + (-(v : E → ℂ)) := rfl
  have hv : ContDiffAt ℝ n (-(v : E → ℂ)) x := (v.smooth n).neg.contDiffAt
  rw [he,iteratedFDeriv_add_apply (u.smooth n).contDiffAt hv,
    iteratedFDeriv_neg_apply]

variable [ProperSpace E] {A : Type*} [TopologicalSpace A] (G : A → 𝓢(E,ℂ))

theorem continuous_decay (hc : ∀ n, Continuous fun z : A × E => jetAt n (G z.1) z.2)
    (hd : ∀ a k n, ∃ B : ℝ, ∀ᶠ b in 𝓝 a, ∀ x : E,
      ‖x‖^(k:ℕ) * ‖jetAt n (G b) x‖ ≤ B) : Continuous G := by
  rw [continuous_iff_continuousAt]
  intro a
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds G (G a)).mpr fun ⟨k,n⟩ ε hε => ?_
  obtain ⟨B,hB⟩ := hd a (k+1) n
  let R := (B+B) / (ε/2)
  have on : ∀ᶠ b in 𝓝 a, ∀ x ∈ closedBall (0:E) R,
      ‖x‖ ^ k * ‖jetAt n (G b) x - jetAt n (G a) x‖ < ε / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ => ?_
    have c : Continuous fun z : A × E => ‖z.2‖ ^ k *
        ‖jetAt n (G z.1) z.2 - jetAt n (G a) z.2‖ :=
      (continuous_snd.norm.pow k).mul ((hc n).sub
        ((hc n).comp (continuous_const.prodMk continuous_snd))).norm
    refine c.continuousAt.eventually_lt continuousAt_const ?_
    simpa using half_pos hε
  filter_upwards [on,hB] with b hb hb'
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ (half_pos hε).le fun x => ?_)
    (half_lt_self hε)
  change ‖x‖^k * ‖jetAt n (G b - G a) x‖ ≤ _
  rw [jetAt_sub]
  by_cases hx : x ∈ closedBall (0:E) R
  · exact (hb x hx).le
  rw [mem_closedBall_zero_iff,not_le] at hx
  have hx' := (div_lt_iff₀ (half_pos hε)).mp hx
  by_contra! hh
  apply not_lt_of_ge (mul_le_mul_of_nonneg_left hh.le (norm_nonneg x))
  calc
    _ = ‖x‖^(k+1) * ‖jetAt n (G b) x - jetAt n (G a) x‖ := by rw [pow_succ]; ring
    _ ≤ ‖x‖^(k+1) * (‖jetAt n (G b) x‖ + ‖jetAt n (G a) x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ B+B := by rw [mul_add]; exact add_le_add (hb' x) (hB.self_of_nhds x)
    _ < _ := hx'

end ChargeLimit
