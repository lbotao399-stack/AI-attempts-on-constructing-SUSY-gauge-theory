import XuGap.Sprint21CriticalRadius

/-!
# Sharpness for the two numerical estimates with variable radii

A continuum of two-level transitions gives the exact profiles E^8 and
E^11. At every order at most 24 these satisfy the split and quadratic
upper bounds for every choice of the radii. No local Ward identity is
asserted for these transitions.
-/

noncomputable section
namespace XuGap.Sprint21.Obstruction

abbrev Channel := ℂ →L[ℂ] ℂ

def level (t : ℝ) : Channel := (t : ℂ) • (1 : Channel)
def gate (E t : ℝ) : Channel := if t ≤ E then 1 else 0
def lower (t : ℝ) : ℝ := t - t^3

/-- The source channel has energy t-t^3, the receiving channel energy t. -/
def read (E t : ℝ) : Channel := gate E t * level (t^8) * gate E (lower t)
def slope (E t : ℝ) : Channel :=
  level t * read E t - read E t * level (lower t)

theorem lower_range {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ lower t ∧ lower t ≤ t := by
  unfold lower
  exact ⟨sub_nonneg.mpr (pow_le_of_le_one ht hu (by norm_num)),sub_le_self _ (by positivity)⟩

theorem level_norm {x : ℝ} (hx : 0 ≤ x) : ‖level x‖ = x := by
  exact (norm_smul (x : ℂ) (1 : Channel)).trans (by simp [Complex.norm_real,Real.norm_of_nonneg hx])

theorem readings {E t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (‖read E t‖ = if t ≤ E then t^8 else 0) ∧
    (‖slope E t‖ = if t ≤ E then t^11 else 0) := by
  by_cases h : t ≤ E
  · have hread : read E t = level (t^8) := by
      simp [read,gate,h,(lower_range ht hu).2.trans h]
    have hs : slope E t = level (t^11) := by
      rw [slope,hread]
      apply ContinuousLinearMap.ext
      intro z
      simp [level,lower]
      ring
    rw [hread,hs,if_pos h,if_pos h,level_norm (by positivity),level_norm (by positivity)]
    exact ⟨rfl,rfl⟩
  · simp [slope,read,gate,h]

/-- The maxima occur at the same label t=E for both readings. -/
theorem maxima {E : ℝ} (he : 0 < E) (hu : E ≤ 1) :
    IsGreatest ((fun t => ‖read E t‖) '' Set.Icc 0 1) (E^8) ∧
    IsGreatest ((fun t => ‖slope E t‖) '' Set.Icc 0 1) (E^11) := by
  have h := readings (E := E) he.le hu
  refine ⟨⟨⟨E,⟨he.le,hu⟩,h.1.trans (if_pos le_rfl)⟩,?_⟩,
    ⟨⟨E,⟨he.le,hu⟩,h.2.trans (if_pos le_rfl)⟩,?_⟩⟩
  · rintro _ ⟨t,ht,rfl⟩
    change ‖read E t‖ ≤ E^8
    rw [(readings (E := E) ht.1 ht.2).1]
    split
    · exact pow_le_pow_left₀ ht.1 ‹t ≤ E› _
    · positivity
  · rintro _ ⟨t,ht,rfl⟩
    change ‖slope E t‖ ≤ E^11
    rw [(readings (E := E) ht.1 ht.2).2]
    split
    · exact pow_le_pow_left₀ ht.1 ‹t ≤ E› _
    · positivity

theorem split_all {E u : ℝ} (he : 0 < E) (hu : 0 < u) :
    E^8 ≤ E^5 * (1/u)^3 + u^2 * E^11 / E := by
  rcases le_total (E*u) 1 with h | h
  · have h' := pow_le_one₀ (by positivity : 0 ≤ E*u) h (n := 3)
    have left : E^8 ≤ E^5 * (1/u)^3 := by
      rw [one_div_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      exact (show E^8 * u^3 = E^5 * (E*u)^3 by ring).trans_le
        ((mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ E^5)).trans_eq (mul_one _))
    exact left.trans (le_add_of_nonneg_right (by positivity))
  · have right : E^8 ≤ u^2 * E^11 / E := by
      calc
        _ ≤ E^8 * (E*u)^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)
        _ = _ := by field_simp; ring
    exact right.trans (le_add_of_nonneg_left (by positivity))

/-- All dimensionless radii Q ≥ 1, even adaptive ones, and every positive
gap parameter V ≤ Q. For the Xu intervals, V = Q / 2^n. -/
theorem quadratic_all {x y e Q V : ℝ} {N : ℕ}
    (he : 0 < e) (hl : e/2 ≤ x) (hu : x ≤ e) (hxy : x ≤ y)
    (hq : 1 ≤ Q) (hv : 0 < V) (hvq : V ≤ Q) (hn : N ≤ 24) :
    x^11 ≤ 16 * (Q/e)^4 * (y^8 * y^8) + Q^4 * e^6 / V^N := by
  have hx : 0 < x := by linarith
  have hq' : 0 < Q := by linarith
  have hy : 0 < y := hx.trans_le hxy
  rcases le_total (x*Q^4) 1 with h | h
  · have hpow : V^N ≤ Q^24 :=
      (pow_le_pow_left₀ hv.le hvq _).trans (pow_le_pow_right₀ hq hn)
    have high : x^11 ≤ Q^4 * e^6 / V^N := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ x^11 * Q^24 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = Q^4 * x^6 * (x*Q^4)^5 := by ring
        _ ≤ Q^4 * e^6 * 1 :=
          mul_le_mul (by gcongr) (pow_le_one₀ (by positivity) h) (by positivity) (by positivity)
        _ = _ := mul_one _
    exact high.trans (le_add_of_nonneg_left (by positivity))
  · have hr : 1 ≤ 2*x/e := (one_le_div he).mpr (by linarith)
    have low : x^11 ≤ 16 * (Q/e)^4 * (y^8 * y^8) := by
      calc
        _ ≤ x^11 * (x*Q^4) := le_mul_of_one_le_right (by positivity) h
        _ ≤ x^11 * (x*Q^4) * (2*x/e)^4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
        _ = 16 * (Q/e)^4 * (x^8 * x^8) := by ring
        _ ≤ _ := by gcongr
    exact low.trans (le_add_of_nonneg_right (by positivity))

/-- The same strictly positive monotone profile works for all starting
energies. It even has a vanishing fifth-order coefficient at zero. -/
theorem obstruction {N : ℕ} (hn : N ≤ 24) :
    MonotoneOn (fun E : ℝ => E^8) (Set.Ici 0) ∧
    (∀ δ : ℝ, 0 < δ → ∀ e : ℝ, 0 < e → e ≤ min 1 δ → e^8 ≤ δ*e^5) ∧
    ∀ e : ℝ, 0 < e → (0 < (e/2)^8) ∧
      Split (fun E => E^8) (fun E => E^11) e 1 ∧
      ∀ a k : ℕ, 2 ≤ a → Quadratic (fun E => E^8) (fun E => E^11) e 16 1 a k N := by
  refine ⟨fun _ hx _ _ h => pow_le_pow_left₀ hx h _,?_,?_⟩
  · intro δ _ e he h
    rw [show e^8 = e^3 * e^5 by ring]
    exact mul_le_mul_of_nonneg_right ((pow_le_of_le_one he.le (le_min_iff.mp h).1
      (by norm_num : 3 ≠ 0)).trans (le_min_iff.mp h).2) (by positivity)
  intro e he
  refine ⟨by positivity,?_,?_⟩
  · intro E hE _ m
    rw [one_mul, Nat.mul_comm 3 m, Nat.mul_comm 2 m, pow_mul, pow_mul, one_div_pow]
    exact split_all hE (by positivity)
  intro a k _ n
  rw [one_mul]
  have hxy : band e (n+1) ≤ band e n :=
    sub_nonneg.mp (by rw [band_gap]; positivity)
  exact quadratic_all he (band_range he (n+1)).1 (band_range he (n+1)).2 hxy
    (one_le_pow₀ (by norm_num)) (by unfold separation; positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left
      (Nat.mul_le_mul_right n (Nat.sub_le a 1)) _)) hn

end XuGap.Sprint21.Obstruction

#print axioms XuGap.Sprint21.Obstruction.lower_range
#print axioms XuGap.Sprint21.Obstruction.level_norm
#print axioms XuGap.Sprint21.Obstruction.readings
#print axioms XuGap.Sprint21.Obstruction.maxima
#print axioms XuGap.Sprint21.Obstruction.split_all
#print axioms XuGap.Sprint21.Obstruction.quadratic_all
#print axioms XuGap.Sprint21.Obstruction.obstruction
