import ChargeLimit.Modulate

/-! A moving multiplier with locally uniform polynomial bounds on its
jets acts continuously on a fixed Schwartz function. The parameter set
may include a boundary. -/
noncomputable section
open Filter SchwartzKernel
open scoped Topology SchwartzMap ContDiff
namespace ChargeLimit.Tubes
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def JetBound (g : V → ℂ) (n p : ℕ) (C : ℝ) : Prop :=
  ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C * (1 + ‖x‖)^p

lemma weighted_product {g : V → ℂ} {C : ℝ} {n p : ℕ} (hg : ContDiff ℝ ∞ g)
    (hb : JetBound g n p C) (f : 𝓢(V,ℂ)) (k : ℕ) (x : V) :
    ‖x‖^k * ‖iteratedFDeriv ℝ n (fun x => g x * f x) x‖ ≤
      2^n * C * (2^(k+p+n) * sn (k+p+n) f) := by
  let m := k+p+n
  let Q := (2^m * sn m f) / (1+‖x‖)^(k+p)
  have hp : 0 < (1+‖x‖)^(k+p) := by positivity
  have hq (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i f x‖ ≤ Q :=
    (le_div_iff₀' hp).mpr (pow_le_sn (Nat.le_add_right _ _) (hi.trans (Nat.le_add_left _ _)) f x)
  have he := product_bound hg (f.smooth ⊤) x (n:=n) (fun i hi => hb i hi x) hq
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
    he (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold Q m
  rw [pow_add (1+‖x‖) k p]
  field_simp

variable [FiniteDimensional ℝ V]
  {A : Type*} [TopologicalSpace A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_multiplied (f : 𝓢(V,ℂ)) (G : A → 𝓢(V,ℂ)) (e : A → E)
    (he : Continuous e) (Γ : E × V → ℂ) (hg : ContDiff ℝ ∞ Γ)
    (hG : ∀ a x, G a x = Γ (e a,x) * f x)
    (hb : ∀ a n, ∃ p C, 0 ≤ C ∧ ∀ᶠ b in 𝓝 a, JetBound (fun x => Γ (e b,x)) n p C) :
    Continuous G := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  apply continuous_decay
  · intro n
    have ht : ContDiff ℝ ∞ (fun z : E × V => Γ z * f z.2) :=
      hg.mul ((f.smooth ⊤).comp contDiff_snd)
    simp only [jetAt,show ∀ a, ⇑(G a) = fun x => Γ (e a,x) * f x from
      fun a => funext (hG a)]
    exact (slice_continuous _ ht n).comp ((he.comp continuous_fst).prodMk continuous_snd)
  · intro a k n
    obtain ⟨p,C,_,hh⟩ := hb a n
    refine ⟨2^n * C * (2^(k+p+n) * sn (k+p+n) f),?_⟩
    filter_upwards [hh] with b hbb x
    unfold jetAt
    rw [show ⇑(G b) = fun x => Γ (e b,x) * f x from funext (hG b)]
    exact weighted_product (hg.comp (contDiff_const.prodMk contDiff_id)) hbb f k x

end ChargeLimit.Tubes
