import ChargeLimit.FlatGram

/-! Adding the two orientations of a reflected current and a
smeared word. The second polarization flips the mixed term. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}
variable {c d x y z : ℝ} {F : ℝ → ℝ → ℝ}

variable {k : ℝ → ℝ}

lemma cross_linear (hk : TimeTest k) (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) (x y : ℝ)
    (he : ∀ t, 0 < t → P t = x*f t + y*g t) :
    cross P k k = x*cross f k k + y*cross g k k := by
  have hi := (entry_integrable hf hk hk).const_mul x
  have hj := (entry_integrable hg hk hk).const_mul y
  rw [cross,cross,cross,← integral_const_mul,← integral_const_mul,← integral_add hi hj]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport k ×ˢ tsupport k
  · simp only [entry,he _ (add_pos (hk.pos hp.1) (hk.pos hp.2))]
    ring
  simp only [entry_off _ hp,mul_zero,add_zero]

lemma cross_scale (hk : TimeTest k) (hf : ContinuousOn f (Ioi 0)) (x : ℝ)
    (he : ∀ t, 0 < t → g t = x*f t) :
    cross g k k = x*cross f k k := by
  simpa only [zero_mul,add_zero] using cross_linear (P:=g) hk hf hf x 0
    (fun t ht => by rw [he _ ht,zero_mul,add_zero])

lemma form_sum {a b b' w w' : ℝ} (hR : 0 < R)
    (hq : 0 ≤ form c (R*a) b w x (R*y))
    (hp : 0 ≤ form c (R*a) b' w' x (-(R*y))) :
    0 ≤ form (2*c) a (R*b + R*b') (w-w') x y := by
  apply nonneg_of_mul_nonneg_right _ hR
  exact (add_nonneg hq hp).trans_eq (by unfold form; ring)

theorem MatrixTest.combine {a a' b b' r : ℝ → ℝ}
    (q : MatrixTest c a b f) (u : MatrixTest c a b' g)
    (hR : 0 < R) (ha : ∀ t, 0 < t → a t = R*a' t)
    (hb : ∀ t, 0 < t → r t = R*(b t + b' t))
    (hc : ContinuousOn a' (Ioi 0)) (hr : ContinuousOn r (Ioi 0)) :
    MatrixTest (2*c) a' r (f-g) := by
  refine ⟨hc,hr,q.mixed.sub u.mixed,fun k hk x y => ?_⟩
  have h₁ := q.positive k hk x (R*y)
  have h₂ := u.positive k hk x (-(R*y))
  rw [cross_scale hk hc R ha] at h₁ h₂
  have hw : cross (f-g) k k = cross f k k - cross g k k := by
    simpa [sub_eq_add_neg] using cross_linear (P:=f-g) hk q.mixed u.mixed 1 (-1)
      (fun t _ => by simp [sub_eq_add_neg])
  rw [hw,cross_linear (P:=r) hk q.word u.word R R (fun t ht => by rw [hb t ht,mul_add])]
  exact form_sum hR h₁ h₂

end ChargeLimit.Flat
