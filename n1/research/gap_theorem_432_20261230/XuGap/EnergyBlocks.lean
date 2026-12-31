import XuGap.EnergyDomain
import XuGap.TimeDilation
import XuGap.UnitBlocks

/-!
# From the unit interval estimate to maps of the common smooth domain

Resolve every input interval at fixed output. Reserve two derivatives
for a convergent majorant, regardless of the previous energy weights.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

theorem unit_energy_weight (r m j k : ℕ) :
    (1+(j:ℝ))^r * (1+(j:ℝ)+k)^m / (1+|(j:ℝ)-k|)^(r+m+2) ≤
      2^(r+m) * (1+(k:ℝ))^(r+m) := by
  have a : 1+(j:ℝ)+k ≤ 2 * (1+(k:ℝ)) * (1+|(j:ℝ)-k|) := by
    nlinarith [le_abs_self ((j:ℝ)-k),abs_nonneg ((j:ℝ)-k),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg ((j:ℝ)-k))]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (1+(j:ℝ)+k)^(r+m) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) k)) _) (by positivity)
    _ ≤ (2 * (1+(k:ℝ)) * (1+|(j:ℝ)-k|))^(r+m) :=
      pow_le_pow_left₀ (by positivity) a _
    _ ≤ _ := by
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (by simp : 1 ≤ 1+|(j:ℝ)-k|) (Nat.le_add_right _ _)) (by positivity)

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}

theorem unit_energy_term {r m j k : ℕ} {C B : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    {A : H →L[ℂ] H}
    (ha : ‖A‖ ≤ C * (1+(j:ℝ)+k)^m / (1+|(j:ℝ)-k|)^(r+m+2) * B) (u : D) :
    (1+(j:ℝ))^r * ‖A (E.piece k u)‖ ≤
      (2^(r+m)*C*B * E.p (r+m+2) u) * (1/(1+(k:ℝ))^2) := by
  have hm := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha
    (norm_nonneg (E.piece k u)))
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1+(j:ℝ))^r)).trans ?_
  have h := mul_le_mul_of_nonneg_right (unit_energy_weight r m j k)
    (show 0 ≤ C*B*‖E.piece k u‖ by positivity)
  refine le_trans (le_of_eq (by ring)) (h.trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (E.dom (r+m+2) k u) (by positivity : 0 ≤ 2^(r+m)*C*B))
    (by positivity : 0 ≤ 1/(1+(k:ℝ))^2))
  rw [pow_add _ (r+m) 2]
  field_simp

theorem unit_energy_sum {r m : ℕ} {C B : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (A : ℕ → ℕ → H →L[ℂ] H) (u w : D)
    (ha : ∀ j k : ℕ,
      ‖A j k‖ ≤ C * (1+(j:ℝ)+k)^m / (1+|(j:ℝ)-k|)^(r+m+2) * B)
    (hr : ∀ j, Tendsto (fun n => ∑ k ∈ Finset.range n, A j k (E.piece k u))
      atTop (𝓝 (E.piece j w))) :
    E.p r w ≤ 2 * (2^(r+m)*C*B * E.p (r+m+2) u) := by
  apply E.least
  intro j
  apply le_of_tendsto ((hr j).norm.const_mul ((1+(j:ℝ))^r))
  refine Eventually.of_forall fun n => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _ => unit_energy_term hc hb (ha j k) u (E := E))).trans
    (band_series (mul_nonneg (by positivity) (apply_nonneg _ _)) n)

structure TimeField (E : EnergyPieces D H) (m : ℕ) (C : ℝ) where
  nonneg : 0 ≤ C
  smear : TimeTest →ₗ[ℂ] Module.End ℂ D
  flow : ℕ → H →L[ℂ] H
  unit : ∀ j, UnitInterval (flow j) j
  block : ℕ → ℕ → ℝ → H →L[ℂ] H
  cont : ∀ j k, Continuous (block j k)
  point : ∀ j k t, ‖block j k t‖ ≤ C * (1+(j:ℝ)+k)^m
  derivative : ∀ j k t, HasLineDerivAt ℝ (block j k)
    (timeAction 1 (flow j) (flow k) (block j k t)) t 1
  resolve : ∀ (f : TimeTest) u j, Tendsto
    (fun n => ∑ k ∈ Finset.range n, (∫ t, f t • block j k t) (E.piece k u))
    atTop (𝓝 (E.piece j (smear f u)))

def unitCost (r m : ℕ) (C : ℝ) : ℝ :=
  2 * (2^(r+m) * (3^(r+m+2) * weightIntegral (volume : Measure ℝ) * C))

theorem unitCost_nonneg (r m : ℕ) {C : ℝ} (h : 0 ≤ C) : 0 ≤ unitCost r m C := by
  have hw := weightIntegral_nonneg (volume : Measure ℝ)
  unfold unitCost
  positivity

theorem TimeField.energy [CompleteSpace H] {m : ℕ} {C : ℝ} (A : TimeField E m C)
    (r : ℕ) (f : TimeTest) (u : D) :
    E.p r (A.smear f u) ≤
      unitCost r m C * blockTest volume (1 : ℝ) (r+m+2) f * E.p (r+m+2) u := by
  have hw := weightIntegral_nonneg (volume : Measure ℝ)
  have := A.nonneg
  refine (unit_energy_sum (E := E) (r := r) (m := m)
    (C := 3^(r+m+2)*weightIntegral (volume : Measure ℝ)*C)
    (B := blockTest volume (1 : ℝ) (r+m+2) f) (by positivity) (apply_nonneg _ _)
    (fun j k => ∫ t, f t • A.block j k t) u _ (fun j k =>
      unit_smear volume f _ _ (A.unit j) (A.unit k) (A.cont j k) (A.point j k)
        (A.derivative j k)) (A.resolve f u)).trans_eq ?_
  unfold unitCost
  ring

end XuGap
