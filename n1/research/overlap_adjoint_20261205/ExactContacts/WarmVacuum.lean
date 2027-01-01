import ExactContacts.MomentCost

/-!
# Uniform exponential integrability under the true vacuum at zero fermion mass
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {B : ℝ}

theorem paid_moment (P : Bool) {F : Config n → ℝ} (u : Continuous F) (w : ∀ U, 0 ≤ F U)
    (a : 0 < c) (r : 1 ≤ B) (g : 0 ≤ β) (k : β ≤ (n:ℝ)^2)
    (e : ∀ U, F U ≤ B^(n^4) * bare P β U)
    (m : scale n β * c^(n^4) ≤ ∫ U, F U ∂linkMeasure n) :
    (∫ U, Real.exp (perSite P β U)*F U ∂linkMeasure n) ≤
      2 * max 1 (B*upperCost/c) * (∫ U, F U ∂linkMeasure n) := by
  have b := zero_lt_one.trans_le r
  have j := upper_pos
  apply root_moment P (le_max_left _ _) u w
  have v := exp_int P (β/2) (bare_continuous (n:=n) P β)
  refine (integral_mono (exp_int P (β/2) u) (v.const_mul (B^(n^4))) ?_).trans ?_
  · intro U
    dsimp only
    rw [mul_left_comm (B^(n^4))]
    exact mul_le_mul_of_nonneg_left (e U) (Real.exp_pos _).le
  rw [integral_const_mul]
  have t := mul_le_mul_of_nonneg_left (warm P n g k) (pow_nonneg b.le (n^4))
  have d := (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (B*upperCost/c)^(n^4)))
  apply t.trans
  refine (le_trans (le_of_eq ?_) d).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (integral_nonneg w))
  rw [div_pow,mul_pow]
  field_simp
  ring

theorem vacuum_moment :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ P : Bool,
      (∫ U, Real.exp (perSite P β U)*weight P β U ∂linkMeasure b.n) ≤
        C * mass P b.n β := by
  obtain ⟨c,h,N,v⟩ := vacuum_floor
  refine ⟨2*max 1 (1*upperCost/c),
    one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left _ _),N,?_⟩
  intro b i β w k P
  rw [←weight_mass b]
  exact paid_moment P (weight_continuous b P β) (weight_nonneg _ _) h le_rfl w k
    (by simpa only [one_pow,one_mul] using weight_bare b.even P β)
    (by rw [weight_mass b]; exact v b i β w k P)

end ExactContacts.Curvature
