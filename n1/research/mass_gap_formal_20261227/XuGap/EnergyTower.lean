import XuGap.FieldPolynomial
import XuGap.ChargeEnergy
import XuGap.SmoothDomain

/-!
# Identifying the zeroth coordinate of the closed tower

The estimate for a unit interval only uses the spectral inequality
on the complement of a cutoff. At the first interval use the Hilbert norm.
-/
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

theorem Superalgebra.powers (A : Superalgebra D) (m : ℕ) (v : D) :
    ‖(A.P 0 ^ m) v‖ ≤ 2^m * ep A.shiftEnergy m v := by
  induction m generalizing v with
  | zero => simp [ep_zero]
  | succ m ih =>
    have hc : Commute (A.P 0) A.shiftEnergy :=
      (Commute.one_right _).add_right (Commute.refl _)
    rw [pow_succ',Module.End.mul_apply]
    refine (A.shift_energy_norm _).trans ?_
    rw [← Module.End.mul_apply,← (hc.pow_left m).eq,Module.End.mul_apply,
      pow_succ',mul_assoc,ep_succ]
    exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)

variable (R : UnitResolution H) (A : Superalgebra R.smooth) {P : ℝ → H →L[ℂ] H}

def MatchesSlices (R : UnitResolution H) (P : ℝ → H →L[ℂ] H) : Prop :=
  ∀ n : ℕ, 0 < n → P n = R.slice n

theorem UnitResolution.band_cost (r : EnergyCut (A.P 0) P) (hp : MatchesSlices R P)
    (m : ℕ) (x : R.smooth) {j : ℕ} (hj : 0 < j) :
    (1+(j:ℝ))^m * ‖R.band j x‖ ≤ (2^m * (2 * 2^m)) * ep A.shiftEnergy m x := by
  have he : R.band j x = R.band j ((x : H) - P j x) := by
    rw [map_sub,hp j hj,R.band_slice,if_neg (lt_irrefl _),sub_zero]
  have hm : (1+(j:ℝ))^m ≤ 2^m * (j:ℝ)^m := by
    have h : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hb := (R.band j).le_of_opNorm_le (R.contract j) ((x : H) - P j x)
  rw [one_mul,← he] at hb
  have h₁ := r.high_powers (Nat.cast_nonneg j) x m
  have h₂ := (P j).le_of_opNorm_le (r.contract _ (Nat.cast_nonneg j)) ((A.P 0 ^ m) x)
  rw [one_mul,Submodule.norm_coe] at h₂
  refine (mul_le_mul hm hb (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left (h₁.trans ((norm_sub_le _ _).trans ?_)) (by positivity)
  rw [Submodule.norm_coe,mul_assoc,two_mul]
  exact add_le_add (A.powers m x) (h₂.trans (A.powers m x))

theorem UnitResolution.tower (r : EnergyCut (A.P 0) P) (hp : MatchesSlices R P) :
    TowerDomain A.shiftEnergy := by
  intro v m
  let C : ℝ := 2^m * (2 * 2^m)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨max ‖v.val 0‖ (C * ‖v.val m‖),fun j => ?_⟩
  rcases j.eq_zero_or_pos with hj | hj
  · subst j
    have h := (R.band 0).le_of_opNorm_le (R.contract 0) (v.val 0)
    refine le_trans ?_ (le_max_left _ _)
    simpa using h
  · refine le_trans ?_ (le_max_right _ _)
    have hs : IsClosed {z : ℕ → H |
        (1+(j:ℝ))^m * ‖R.band j (z 0)‖ ≤ C * ‖z m‖} :=
      isClosed_le (continuous_const.mul (((R.band j).continuous.comp
        (continuous_apply 0)).norm)) (continuous_const.mul (continuous_apply m).norm)
    refine closure_minimal (s := (LinearMap.range (powerColumn A.shiftEnergy) : Set (ℕ → H)))
      ?_ hs v.property
    rintro _ ⟨x,rfl⟩
    change (1+(j:ℝ))^m * ‖R.band j ((A.shiftEnergy^0) x)‖ ≤ C * _
    rw [pow_zero,Module.End.one_apply]
    exact R.band_cost A r hp m x hj

theorem UnitResolution.field_order [CompleteSpace H] (r : EnergyCut (A.P 0) P)
    (hp : MatchesSlices R P) (F : CoreField R.smooth) :
    F.Polynomial A.shiftEnergy := (R.tower A r hp).polynomial A.up F

#print axioms XuGap.Superalgebra.powers
#print axioms XuGap.UnitResolution.band_cost
#print axioms XuGap.UnitResolution.tower
#print axioms XuGap.UnitResolution.field_order

end XuGap
