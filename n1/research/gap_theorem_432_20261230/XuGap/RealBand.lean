import Mathlib
import MassGapBootstrap

/-!
# The shrinking energy intervals in Xu §7 and Appendix E.2

Realize the discrete estimate in the nonnegative reals. Choose the radius
before the energy and use the physical energies in the input estimates.
-/

noncomputable section

open Filter

open scoped NNReal

namespace XuGap

private theorem halfPow (n : ℕ) :
    Nat.rec (1 : ℝ≥0) (fun _ y => (1/2 : ℝ≥0) * y) n = (1/2 : ℝ≥0)^n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => exact (congrArg ((1/2 : ℝ≥0) * ·) ih).trans (pow_succ' _ n).symm

/-- The scale used by the discrete proof exists with the physical order and product. -/
scoped instance realScale : MassGapBootstrap.Scale ℝ≥0 where
  zero := 0
  one := 1
  half := 1/2
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  le_refl := le_refl
  le_trans := le_trans
  zero_le := fun _ => zero_le
  add_le_add := fun h k => add_le_add h k
  mul_le_mul := fun h k => mul_le_mul' h k
  half_add_half := by apply NNReal.eq; push_cast; norm_num
  half_small := by norm_num
  shrink := by
    intro x
    have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ≥0))
      (by apply NNReal.coe_lt_coe.mp; push_cast; norm_num)).const_mul x
    rw [mul_zero] at h
    obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))).exists
    exact ⟨n, by rw [halfPow]; exact le_of_lt hn⟩
  detect := by
    intro x hx
    have h := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ≥0))
      (by apply NNReal.coe_lt_coe.mp; push_cast; norm_num)
    obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds (pos_of_ne_zero hx))).exists
    exact ⟨n, by rw [halfPow]; exact le_of_lt hn⟩

theorem up_real (n : ℕ) : ((MassGapBootstrap.up n : ℝ≥0) : ℝ) = 2^n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    change (↑((1 + 1 : ℝ≥0) * (MassGapBootstrap.up n : ℝ≥0)) : ℝ) = _
    rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, ih, pow_succ']
    norm_num

theorem down_real (n : ℕ) : ((MassGapBootstrap.down n : ℝ≥0) : ℝ) = (1/2:ℝ)^n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    change (↑((1/2 : ℝ≥0) * (MassGapBootstrap.down n : ℝ≥0)) : ℝ) = _
    rw [NNReal.coe_mul, ih, pow_succ']
    push_cast
    rfl

/-- An exact real version of the dyadic estimate. -/
theorem vanishes_real (c t l k a : ℕ) (b g : ℕ → ℝ) (x : ℝ)
    (hb : ∀ n, 0 ≤ b n) (hg : ∀ n, 0 ≤ g n) (hx : 0 ≤ x)
    (hk : a + c + 26 ≤ 3 * k) (ha : 2 * k + 2 * c + 26 ≤ a)
    (hl : a + 2 * k + t + c + 26 ≤ 24 * l)
    (split : ∀ n m : ℕ, b (n+1) ≤ 2^c * ((1/2:ℝ)^(3*m) + 2^(2*m) * g (n+1)))
    (quad : ∀ n, g (n+1) ≤
      2^(c + 4*l + 8*n) * (b n * b n) + 2^t * (1/2:ℝ)^(44*l + 40*n))
    (start : b 0 ≤ (1/2:ℝ)^(a + 12*l)) (below : ∀ n, x ≤ b n) : x = 0 := by
  suffices h : (⟨x,hx⟩ : ℝ≥0) = 0 from congrArg (fun z : ℝ≥0 => (z : ℝ)) h
  refine MassGapBootstrap.vanishes (K := ℝ≥0) c t l k a (fun n => ⟨b n,hb n⟩)
    (fun n => ⟨g n,hg n⟩) ⟨x,hx⟩ hk ha hl ?_ ?_ ?_ below
  · intro n m
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, NNReal.coe_mul, up_real, down_real]
    exact split n m
  · intro n
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, NNReal.coe_mul, up_real, down_real]
    exact quad n
  · apply NNReal.coe_le_coe.mp
    simp only [down_real]
    exact start

/-- The energy cutoff in Appendix E.2. -/
def band (e : ℝ) (n : ℕ) : ℝ := e / 2 * (1 + (1/2 : ℝ)^n)

@[simp] theorem band_zero (e : ℝ) : band e 0 = e := by unfold band; ring

theorem band_range {e : ℝ} (he : 0 < e) (n : ℕ) :
    e/2 ≤ band e n ∧ band e n ≤ e := by
  have hp : 0 ≤ (1/2:ℝ)^n := by positivity
  have hu : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold band
  constructor <;> nlinarith

theorem band_gap (e : ℝ) (n : ℕ) :
    band e n - band e (n+1) = e/4 * (1/2:ℝ)^n := by
  unfold band
  rw [pow_succ]
  ring

private theorem scale_split {e E B G C s w : ℝ} (he : 0 < e)
    (hl : e/2 ≤ E) (hu : E ≤ e) (hG : 0 ≤ G)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (h : B ≤ C * (E^5 * s + w * G / E)) :
    B/e^5 ≤ (2*C) * (s + w * (G/e^6)) := by
  have hE : 0 < E := by linarith
  have hr : e/E ≤ 2 := (div_le_iff₀ hE).mpr (by linarith)
  have hp : (E/e)^5 ≤ 2 := le_trans
    (pow_le_one₀ (by positivity) ((div_le_one he).mpr hu)) (by norm_num)
  calc
    _ ≤ C * (E^5 * s + w * G / E) / e^5 := div_le_div_of_nonneg_right h (by positivity)
    _ = C * ((E/e)^5 * s + (e/E) * (w * (G/e^6))) := by field_simp
    _ ≤ C * (2 * s + 2 * (w * (G/e^6))) := by gcongr
    _ = _ := by ring

private theorem scale_quad {e B G C T r s : ℝ} (he : 0 < e)
    (h : G ≤ C * r * (B * B) / e^4 + T * s * e^6) :
    G/e^6 ≤ C * r * ((B/e^5) * (B/e^5)) + T * s := by
  calc
    _ ≤ (C * r * (B * B) / e^4 + T * s * e^6) / e^6 :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

/-- Xu (7.3), (7.5) on dyadic transfers and the derivative estimate in Appendix E.2.
The coefficient on the high intermediate energy contribution is fixed *before*
the choice of radius. The strict initial bound need hold only along a sequence. -/
theorem empty_band (B G : ℝ → ℝ) (C T e₀ : ℝ)
    (hC : 0 ≤ C)
    (hB : ∀ E, 0 ≤ B E) (hG : ∀ E, 0 ≤ G E)
    (hmono : ∀ x y, 0 < x → x ≤ y → y ≤ e₀ → B x ≤ B y)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ e, 0 < e ∧ e ≤ e₀ ∧ B e ≤ δ * e^5)
    (hsplit : ∀ E, 0 < E → E ≤ e₀ → ∀ m : ℕ,
      B E ≤ C * (E^5 * (1/2:ℝ)^(3*m) + 2^(2*m) * G E / E))
    (hquad : ∀ e, 0 < e → e ≤ e₀ → ∀ l : ℕ, 2 ≤ l → ∀ n : ℕ,
      G (band e (n+1)) ≤
        C * 2^(4*l + 8*n) * (B (band e n) * B (band e n)) / e^4 +
        T * (1/2:ℝ)^(44*l + 40*n) * e^6) :
    ∃ e, 0 < e ∧ e ≤ e₀ ∧ B (e/2) = 0 := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (2*C) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k,a,l₀,hk,ha,hl₀⟩ := MassGapBootstrap.exponents_exist c t
  let l := l₀ + 2
  have hl : a + 2 * k + t + c + 26 ≤ 24 * l := by omega
  obtain ⟨e,he,he₀,hstart⟩ := hsmall ((1/2:ℝ)^(a+12*l)) (by positivity)
  have hE (n : ℕ) : 0 < band e n ∧ band e n ≤ e₀ :=
    ⟨lt_of_lt_of_le (by positivity) (band_range he n).1, (band_range he n).2.trans he₀⟩
  refine ⟨e,he,he₀,?_⟩
  suffices hempty : B (e/2) / e^5 = 0 by
    exact (div_eq_zero_iff.mp hempty).resolve_right (by positivity)
  refine vanishes_real c t l k a (fun n => B (band e n)/e^5) (fun n => G (band e n)/e^6)
    (B (e/2)/e^5) (fun _ => div_nonneg (hB _) (by positivity))
      (fun _ => div_nonneg (hG _) (by positivity)) (div_nonneg (hB _) (by positivity))
      hk ha hl ?_ ?_ ?_ ?_
  · intro n m
    refine le_trans (scale_split he (band_range he _).1 (band_range he _).2
      (hG _) hC (by positivity) (by positivity)
      (hsplit _ (hE (n+1)).1 (hE (n+1)).2 m)) ?_
    exact mul_le_mul_of_nonneg_right hc.le
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (div_nonneg (hG _) (by positivity))))
  · intro n
    refine le_trans (scale_quad he (hquad e he he₀ l (by omega) n)) ?_
    rw [Nat.add_assoc c (4*l) (8*n), pow_add (2:ℝ) c]
    have hcu : C ≤ (2:ℝ)^c := by linarith
    have hb := hB (band e n)
    gcongr
  · simp only [band_zero]
    exact (div_le_iff₀ (by positivity : 0 < e^5)).mpr hstart
  · intro n
    exact div_le_div_of_nonneg_right
      (hmono _ _ (by positivity) (band_range he n).1 (hE n).2) (by positivity)

end XuGap
