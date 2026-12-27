import XuGap.WindowFrame

/-!
# Odd shell estimates, uniform in the sector after block averaging

Apply a mass projection to the output vacuum column. Its boost uses
the same projection in the new frame. The shell multiplier acts by
translation of that projected column. No locality is required of the
mass projection or of a spectrally truncated field.
-/
noncomputable section
open Real Filter Topology MeasureTheory
open scoped SchwartzMap
namespace XuGap

variable {Λ : Type*} {H : Λ → Type*}
    [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℂ (H l)]
    [∀ l, CompleteSpace (H l)]
    {A : ∀ l, ℝ → Momentum → H l →L[ℂ] H l}
    {P : ∀ l, ℝ → H l →L[ℂ] H l} {Ω : ∀ l, H l} {w K s : ℝ} {n : ℕ}
    {W : ∀ l, ℝ → ℕ → H l →L[ℂ] H l}

/-- W is the mass-window projection in the original frame. -/
structure WindowOdd (W : ∀ l, ℝ → ℕ → H l →L[ℂ] H l)
    (a : ∀ l, TimelikeOdd (P l) (Ω l) w (A l)) where
  R : ℝ
  family : SectorOrbits (fun l => (a l).frame.T) R
    (fun l => (a l).frame.v) (fun l => (a l).frame.w)
  intertwine : ∀ l b n E, 0 < E → E ≤ 1 → ∀ x,
    (a l).boost E (W l b n x) = (a l).frame.T.P (massSlice b n) ((a l).boost E x)
  intersect : ∀ l b n E, 0 < E → E ≤ 1 → ∀ x,
    (a l).frame.T.P (massSlice b n) ((a l).frame.T.P (boostedInterior E) x) =
      (a l).frame.T.P (windowBoost E b n) x
  translate : ∀ l b n x y, W l b n ((a l).U x y) = (a l).U x (W l b n y)

variable {a : ∀ l, TimelikeOdd (P l) (Ω l) w (A l)}
    (u : WindowOdd W a)
include u

omit [∀ l, CompleteSpace (H l)] in
theorem WindowOdd.restrict (l : Λ) (b : ℝ) (n : ℕ) (E : ℝ) (he : 0 < E) (hu : E ≤ 1) :
    ‖W l b n (P l E (A l E 0 (Ω l)))‖ / E^(w+1) =
      ‖(a l).frame.T.P (windowBoost E b n) (a l).frame.b‖ / E := by
  rw [← ((a l).boost E).norm_map (W l b n _),u.intertwine l b n E he hu,
    (a l).cov E he hu,map_smul,u.intersect l b n E he hu,boost_weight he,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ E^w),
    Real.rpow_add he,Real.rpow_one]
  field_simp
  ring

theorem WindowOdd.point (hK : 0 < K) (hs : 0 < s) (hn : 0 < n) :
    MeanSmall (fun l j =>
      ‖W l (K*trialEnergy j) n (P l (s*trialEnergy j) (A l (s*trialEnergy j) 0 (Ω l)))‖ /
        (s*trialEnergy j)^(w+1)) := by
  refine MeanSmall.compare ?_
    (InteriorFrame.mean_window (fun l => (a l).frame) u.family hK hs hn) ?_
  · intro l j
    have := trialEnergy_pos j
    positivity
  filter_upwards [trial_small hs] with j he
  exact fun l => (u.restrict l _ _ _ he.1 he.2).le

theorem WindowOdd.shell (hK : 0 < K) (hs : 0 < s) (hn : 0 < n)
    (ha : ∀ l E, 0 < E → E ≤ 1 → RegularBand (A l E))
    (g : 𝓢(Momentum, ℂ)) (τ : ℝ → ℝ) :
    MeanSmall (fun l j =>
      let E := s*trialEnergy j
      ‖W l (K*trialEnergy j) n (P l E (shellRead g (τ E) (A l E) (Ω l)))‖ /
      E^(w+1)) := by
  refine MeanSmall.compare ?_ ((u.point hK hs hn).mul (shellCost_nonneg g)) ?_
  · intro l j
    have := trialEnergy_pos j
    positivity
  filter_upwards [trial_small hs] with j he
  intro l
  let E := s*trialEnergy j
  let V := W l (K*trialEnergy j) n
  change ‖(V.comp (P l E)) (shellRead g (τ E) (A l E) (Ω l))‖ / E^(w+1) ≤
    shellCost g * (‖V (P l E (A l E 0 (Ω l)))‖ / E^(w+1))
  rw [vacuumRead_shell (ha l E he.1 he.2),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg he.1.le _)
  apply shellRead_norm
  intro x
  dsimp only [ContinuousLinearMap.comp_apply,V]
  rw [(a l).move E he.1 he.2,u.translate,LinearIsometryEquiv.norm_map]

#print axioms XuGap.WindowOdd.restrict
#print axioms XuGap.WindowOdd.point
#print axioms XuGap.WindowOdd.shell
end XuGap
