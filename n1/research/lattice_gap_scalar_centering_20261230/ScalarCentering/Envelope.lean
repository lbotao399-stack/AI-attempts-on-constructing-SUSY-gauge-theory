import ScalarCentering.Geometry
import ScalarCentering.Level
import ScalarCentering.Rate

namespace ScalarCentering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Box} {f : Point → E} {W H γ K : ℝ}

/-- The level-wise majorant for the slope will have this particular form. -/
def Envelope (X : Box) (f : Point → E) (K γ : ℝ) : Prop :=
  ∀ t, Variation (X.a t) (K * pace X.L (-γ) t * X.a t ^ 2) (gridSum (X.n t) (X.a t) f)

omit [NormedSpace ℝ E] in
theorem increase_variation {a B D : ℝ} (ha : 0 < a)
    (hv : Variation a B f) (h : B ≤ D) : Variation a D f := by
  intro x y
  exact (hv x y).trans (mul_le_mul_of_nonneg_right h (le_min (norm_nonneg _) ha.le))

theorem box_weight (X : Box) (hW : 0 ≤ W) (t : ℕ) : (W + X.a t)^4 ≤ (W + 1)^4 := by
  obtain ⟨ha, hl, h1⟩ := spacing X t
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (hl.trans h1) W) _

theorem five_envelope (hW : 0 ≤ W) (hH : 0 ≤ H)
    (prof : ∀ i, ∃ J : PureJet X.side 5 f i,
      Localized X.side W (J.J 5) ∧ ∀ u, ‖J.J 5 u‖ ≤ H) :
    Envelope X f (4 * (W + 1)^4 * H * X.h^2) 2 := by
  intro t
  have h := prof
  rw [side_at X t] at h
  have ha := (spacing X t).1
  refine increase_variation ha (smooth_grid ha hW hH h) ?_
  have he : X.h^2 * pace X.L (-(2 : ℝ)) t = X.a t ^ 2 := by
    have hp := mesh_power (ratio_pos X) X.hpos.le 2 t
    norm_cast at hp
    simpa [Box.a, Real.rpow_two] using hp.symm
  calc
    _ ≤ 4 * ((W + 1)^4 * H * X.a t ^ 4) := by
      gcongr 4 * (?_ * H * _)
      exact box_weight X hW t
    _ = _ := by
      rw [mul_assoc (4 * _ * H) _ _, he]
      ring

/-- The third derivative can be tested at small distances on the cover. -/
def ThirdHolder (X : Box) (W H γ : ℝ) (f : Point → E) : Prop :=
  ∀ i, ∃ J : PureJet X.side 3 f i, Localized X.side W (J.J 3) ∧
    ∀ u x y, |y - x| ≤ 1 →
      ‖J.J 3 (u + step i y) - J.J 3 (u + step i x)‖ ≤ H * |y - x| ^ γ

theorem holder_envelope (hW : 0 ≤ W) (hH : 0 ≤ H) (hγ : 0 ≤ γ)
    (prof : ThirdHolder X W H γ f) :
    Envelope X f (8 * (W + 1)^4 * H * X.h^γ) γ := by
  intro t
  obtain ⟨ha, hl, h1⟩ := spacing X t
  have hj := prof
  unfold ThirdHolder at hj
  rw [side_at X t] at hj
  have hv : Variation (X.a t) (4 * (2 * (W + X.a t)^4 * (H * X.a t ^ γ) * X.a t ^ 2))
      (gridSum (X.n t) (X.a t) f) := by
    apply modulus_grid ha hW (by positivity)
    intro i
    obtain ⟨J, hs, ho⟩ := hj i
    refine ⟨J, hs, ?_⟩
    intro u x y hxy
    exact (ho u x y (hxy.trans (hl.trans h1))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxy hγ) hH)
  apply increase_variation ha hv
  calc
    _ ≤ 4 * (2 * (W + 1)^4 * (H * X.a t ^ γ) * X.a t ^ 2) := by
      gcongr 4 * (2 * ?_ * _ * _)
      exact box_weight X hW t
    _ = _ := by
      have he : X.a t ^ γ = X.h ^ γ * pace X.L (-γ) t :=
        mesh_power (ratio_pos X) X.hpos.le γ t
      rw [he]
      ring

end ScalarCentering

#print axioms ScalarCentering.increase_variation
#print axioms ScalarCentering.box_weight
#print axioms ScalarCentering.five_envelope
#print axioms ScalarCentering.holder_envelope
