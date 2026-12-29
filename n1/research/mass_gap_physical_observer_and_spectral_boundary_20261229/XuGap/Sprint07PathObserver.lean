import XuGap.Sprint07ActualOverlap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
The measured column in counting coordinates. A path label records the
entire list of averaging choices, with its true endpoint and all transports.
For a coarse ratio b and total wave W the unscaled row factor is
σ b², where σ = exp(W/2) / sqrt b. No smoothing order is imposed.
-/

noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 LinearMap
open scoped InnerProductSpace

abbrev Fibre := EuclideanSpace ℂ (Fin 4 × Fin 3)

variable {n m : ℕ} {Ω : Type*} [Fintype Ω]

def site (r : Site n) : Fine n →ₗ[ℂ] Fibre where
  toFun x := fun j => x (r, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem site_norm (x : Fine n) : ‖x‖^2 = ∑ r, ‖site r x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp only [PiLp.norm_sq_eq_of_L2]
  rfl

theorem site_inner (x y : Fine n) : ⟪x, y⟫_ℂ = ∑ r, ⟪site r x, site r y⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  rfl

variable (p : Site m → Site n × Ω → ℝ)
  (T : Site m → Site n × Ω → Fibre →ₗᵢ[ℂ] Fibre)
  (b σ : ℝ)

/-- Path weights multiply transported fibres before summation, so all
interference between windings, orders and auxiliary frames is retained. -/
def retained : Fine n →ₗ[ℂ] Fine m where
  toFun x := fun j => (((σ * b^2 : ℝ) : ℂ) •
    ∑ a, (p j.1 a : ℂ) • T j.1 a (site a.1 x)) j.2
  map_add' x y := by
    apply PiLp.ext
    intro j
    simp only [map_add, smul_add, Finset.sum_add_distrib, PiLp.add_apply]
  map_smul' c x := by
    apply PiLp.ext
    intro j
    simp only [map_smul, RingHom.id_apply]
    simp_rw [smul_comm (p j.1 _ : ℂ) c, ← Finset.smul_sum,
      smul_comm ((σ * b^2 : ℝ) : ℂ) c, PiLp.smul_apply]

theorem retained_site (x : Fine n) (r : Site m) :
    site r (retained p T b σ x) =
      ((σ * b^2 : ℝ) : ℂ) • ∑ a, (p r a : ℂ) • T r a (site a.1 x) := rfl

/-- Jensen at one root, directly from the probability normalization. -/
theorem root_bound (x : Fine n) (r : Site m)
    (hp : ∀ a, 0 ≤ p r a) (hr : ∑ a, p r a = 1) :
    ‖site r (retained p T b σ x)‖^2 ≤
      (σ * b^2)^2 * ∑ a, p r a * ‖site a.1 x‖^2 := by
  rw [retained_site, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (f := p r) (g := fun a => p r a * ‖site a.1 x‖^2)
    (r := fun a => ‖(p r a : ℂ) • T r a (site a.1 x)‖)
    (fun i _ => hp i) (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (by
      intro i _
      dsimp only
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, LinearIsometry.norm_map,
        mul_pow, sq_abs, pow_two (p r i), mul_assoc])
  rwa [hr, one_mul] at h

/-- The four-dimensional endpoint occupancy b⁻⁴ exactly compensates the
squared b² factor. The original wave is kept in the conclusion. -/
theorem column_bound (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1) (x : Fine n) :
    ‖retained p T b σ x‖^2 ≤ σ^2 * ‖x‖^2 := by
  rw [site_norm, site_norm x]
  refine (Finset.sum_le_sum (fun r _ => root_bound p T b σ x r (hp r) (hr r))).trans ?_
  rw [← Finset.mul_sum]
  simp_rw [Fintype.sum_prod_type (fun a : Site n × Ω => p _ a * ‖site a.1 x‖^2)]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  simp only [← Finset.sum_mul]
  apply le_of_eq
  calc
    _ = σ^2 * (b^4 * (∑ r, ∑ o, p r (t, o))) * ‖site t x‖^2 := by ring
    _ = _ := by rw [hc, mul_one]

/-- A dual row bound valid also when y is chosen using the entire history. -/
theorem dual_bound (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1) (y : Fine m) :
    ‖adjoint (retained p T b σ) y‖^2 ≤ σ^2 * ‖y‖^2 := by
  let B := retained p T b σ
  let z := adjoint B y
  have hi : ‖z‖^2 ≤ ‖B z‖ * ‖y‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change RCLike.re ⟪z, adjoint B y⟫_ℂ ≤ _
    rw [adjoint_inner_right]
    exact re_inner_le_norm _ _
  by_cases hz : ‖z‖^2 = 0
  · exact hz.le.trans (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz))
  change ‖z‖^2 * ‖z‖^2 ≤ _
  rw [← pow_two]
  apply (pow_le_pow_left₀ (sq_nonneg _) hi 2).trans
  rw [mul_pow, mul_right_comm (σ^2)]
  exact mul_le_mul_of_nonneg_right (column_bound p T b σ hp hr hc z) (sq_nonneg _)

variable [NeZero n] (U : Config n)

/-- Formula for a projected component of the genuine dual. The transported
amplitudes are added before taking the squared modulus. -/
theorem path_coefficient (q : ℝ) (y : Fine m) (i : Slot n) :
    (basis U).repr (observed U (retained p T b σ) q y) i =
      if q ≤ energy U i then
        ∑ r, ((σ * b^2 : ℝ) : ℂ) * ∑ a, (p r a : ℂ) *
          ⟪T r a (site a.1 (basis U i)), site r y⟫_ℂ
      else 0 := by
  rw [projected_coefficient, site_inner]
  simp only [retained_site, inner_smul_left, Complex.conj_ofReal, sum_inner]

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.Fibre
#print axioms XuGap.Sprint07.Actual.site
#print axioms XuGap.Sprint07.Actual.site_norm
#print axioms XuGap.Sprint07.Actual.site_inner
#print axioms XuGap.Sprint07.Actual.retained
#print axioms XuGap.Sprint07.Actual.retained_site
#print axioms XuGap.Sprint07.Actual.root_bound
#print axioms XuGap.Sprint07.Actual.column_bound
#print axioms XuGap.Sprint07.Actual.dual_bound
#print axioms XuGap.Sprint07.Actual.path_coefficient
