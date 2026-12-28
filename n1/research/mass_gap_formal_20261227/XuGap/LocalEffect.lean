import XuGap.GraphApprox
import Mathlib.Tactic.Ring

/-!
# A quantitative form of vacuum separation for one local field

The set Λ specifies tests for localization. The diagonal pairs are the
commutant of the local algebra. One extra pair implements grading.
For an odd field the two entries in that pair have opposite signs.
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev LocalTests (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Set ((H →L[ℂ] H) × (H →L[ℂ] H))

def LocalEven (Λ : LocalTests H) (A : H →L[ℂ] H) : Prop :=
  ∀ p ∈ Λ, ∀ v, A (p.2 v) = p.2 (A v)

structure OrthogonalBand (P : H →L[ℂ] H) : Prop where
  contraction : ‖P‖ ≤ 1
  hermitian : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ
  idem : ∀ x, P (P x) = P x

def SmallBall (P : H →L[ℂ] H) (Ω : H) (Λ : LocalTests H) (ρ : ℝ) : Prop :=
  ∀ A : H →L[ℂ] H, LocalEven Λ A → ‖A‖ ≤ 1 →
    ‖P.comp (A.comp P) - ⟪Ω,A Ω⟫_ℂ • P‖ ≤ ρ

variable {P : H →L[ℂ] H} {Ω : H} {Λ : LocalTests H} {ρ : ℝ}

theorem OrthogonalBand.apply (p : OrthogonalBand P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using P.le_of_opNorm_le p.contraction x

theorem SmallBall.quadratic (h : SmallBall P Ω Λ ρ) (p : OrthogonalBand P)
    {A : H →L[ℂ] H} (ha : LocalEven Λ A) (hc : ‖A‖ ≤ 1) (v : H) :
    (⟪P v,A (P v)⟫_ℂ).re ≤ ρ * ‖v‖^2 + (⟪Ω,A Ω⟫_ℂ).re * ‖P v‖^2 := by
  let B := P.comp (A.comp P) - ⟪Ω,A Ω⟫_ℂ • P
  have hb := (re_inner_le_norm (𝕜 := ℂ) v (B v)).trans
    (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le (h A ha hc) v) (norm_nonneg v))
  have hv : ⟪v,P v⟫_ℂ = (↑(‖P v‖^2) : ℂ) := by
    rw [← p.idem v, ← p.hermitian, p.idem, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  change (⟪v, P (A (P v)) - ⟪Ω,A Ω⟫_ℂ • P v⟫_ℂ).re ≤ _ at hb
  rw [inner_sub_right, inner_smul_right, hv, ← p.hermitian,
    Complex.sub_re, Complex.re_mul_ofReal] at hb
  linarith

variable [CompleteSpace H]

def FieldGraph.Affiliated (S : FieldGraph H) (Λ : LocalTests H) : Prop :=
  ∀ p ∈ Λ, S.Stable p.1 p.2 ∧ S.Stable (adjoint p.1) (adjoint p.2)

variable {S : FieldGraph H} {z : H} {t r : ℝ}

theorem FieldGraph.even_effect (h : S.Affiliated Λ) (t : ℝ) :
    LocalEven Λ (S.effect t) :=
  fun q hq v => (S.local_blocks t (h q hq).1 (h q hq).2 v).1

theorem FieldGraph.effect_on_band (h : S.Affiliated Λ) (p : OrthogonalBand P)
    (a : SmallBall P Ω Λ ρ) (k : S.Dual Ω z) (ht : 0 < t) (hr : 0 ≤ r)
    (e : ρ + (‖z‖ / t)^2 ≤ r^2) (v : H) :
    ‖S.effect t (P v)‖ ≤ r * ‖v‖ := by
  have b : ‖S.effect t (P v)‖^2 ≤ (r * ‖v‖)^2 := by
    refine (S.effect_square t (P v)).trans ((a.quadratic p (even_effect h t)
      (S.effect_contract t) v).trans ?_)
    have l := mul_le_mul (S.vacuum_cut ht k)
      (pow_le_pow_left₀ (norm_nonneg _) (p.apply v) 2) (sq_nonneg _) (sq_nonneg _)
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg ‖v‖)]
  exact le_of_sq_le_sq b (by positivity)

theorem FieldGraph.band_effect (h : S.Affiliated Λ) (p : OrthogonalBand P)
    (a : SmallBall P Ω Λ ρ) (k : S.Dual Ω z) (ht : 0 < t) (hr : 0 ≤ r)
    (e : ρ + (‖z‖ / t)^2 ≤ r^2) (v : H) :
    ‖P (S.effect t v)‖ ≤ r * ‖v‖ := by
  let u := P (S.effect t v)
  have b : ‖u‖^2 ≤ r * ‖u‖ * ‖v‖ := by
    have bs := (re_inner_le_norm (𝕜 := ℂ) (S.effect t (P u)) v).trans
      (mul_le_mul_of_nonneg_right (effect_on_band h p a k ht hr e u) (norm_nonneg v))
    rw [S.effect_symm, p.hermitian] at bs
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm.le.trans bs
  change ‖u‖ ≤ _
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu]
    positivity
  apply le_of_mul_le_mul_left _ hu
  nlinarith

theorem FieldGraph.separate (h : S.Affiliated Λ) (p : OrthogonalBand P)
    (a : SmallBall P Ω Λ ρ) (k : S.Dual Ω z) (ht : 0 < t) (hr : 0 ≤ r)
    (e : ρ + (‖z‖ / t)^2 ≤ r^2) (B : H →L[ℂ] H) (hb : ∀ v, S.Rel (P v) (B v)) :
    ‖P.comp B‖ ≤ t + r * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hu := (p.apply _).trans ((S.cut_error ht (hb v)).trans
    (mul_le_mul_of_nonneg_left (p.apply v) ht.le))
  have hv := (band_effect h p a k ht hr e (B v)).trans
    (mul_le_mul_of_nonneg_left (B.le_opNorm v) hr)
  rw [map_sub] at hu
  rw [add_mul, mul_assoc r]
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le (P (B v)) (P (S.effect t (B v))))).trans (add_le_add hu hv)

#print axioms XuGap.OrthogonalBand.apply
#print axioms XuGap.SmallBall.quadratic
#print axioms XuGap.FieldGraph.even_effect
#print axioms XuGap.FieldGraph.effect_on_band
#print axioms XuGap.FieldGraph.band_effect
#print axioms XuGap.FieldGraph.separate

end XuGap
