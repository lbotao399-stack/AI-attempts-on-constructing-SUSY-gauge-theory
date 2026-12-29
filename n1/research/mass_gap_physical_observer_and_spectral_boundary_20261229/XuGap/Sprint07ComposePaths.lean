import XuGap.Sprint07EndpointWeights

/-!
Each composite label stores the actual intermediate site and both path
labels. The isometries may depend on all the data of a fixed history.
-/

noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01

variable {n m k : ℕ} {A C : Type*} [Fintype A] [Fintype C]

theorem path_order {X : Type*} [AddCommMonoid X] (f : Site n → Site m × C → A → X) :
    (∑ a : Site n × ((Site m × C) × A), f a.1 a.2.1 a.2.2) =
      ∑ j : Site m × C, ∑ a : Site n × A, f a.1 j a.2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (fun p : (Site m × C) × A => f _ p.1 p.2)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Fintype.sum_prod_type (fun a : Site n × A => f a.1 j a.2)).symm

variable (p : Site m → Site n × A → ℝ) (r : Site k → Site m × C → ℝ)

def jointWeight (t : Site k) (a : Site n × ((Site m × C) × A)) : ℝ :=
  r t a.2.1 * p a.2.1.1 (a.1, a.2.2)

omit [Fintype A] [Fintype C] in
theorem joint_nonneg (hp : ∀ s a, 0 ≤ p s a) (hr : ∀ t j, 0 ≤ r t j)
    (t : Site k) (a : Site n × ((Site m × C) × A)) :
    0 ≤ jointWeight p r t a := mul_nonneg (hr _ _) (hp _ _)

theorem joint_row (hp : ∀ s, ∑ a, p s a = 1) (hr : ∀ t, ∑ j, r t j = 1) (t : Site k) :
    ∑ a, jointWeight p r t a = 1 := by
  rw [show (∑ a, jointWeight p r t a) =
    ∑ j : Site m × C, ∑ a : Site n × A, r t j * p j.1 a from
      path_order (fun x j i => r t j * p j.1 (x, i))]
  simp_rw [← Finset.mul_sum, hp, mul_one, hr]

theorem joint_column (b c : ℝ)
    (hp : ∀ x, b^4 * (∑ s, ∑ i, p s (x, i)) = 1)
    (hr : ∀ s, c^4 * (∑ t, ∑ j, r t (s, j)) = 1) (x : Site n) :
    (c * b)^4 * (∑ t, ∑ a, jointWeight p r t (x, a)) = 1 := by
  have row (t) : (∑ a, jointWeight p r t (x, a)) =
      ∑ s, (∑ j, r t (s, j)) * ∑ i, p s (x, i) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [jointWeight, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [row]
  rw [Finset.sum_comm, mul_comm c b, mul_pow, mul_assoc, Finset.mul_sum]
  simp_rw [← Finset.sum_mul, ← mul_assoc, hr, one_mul]
  exact hp x

variable (T : Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
  (R : Site k → Site m × C → Fibre →ₗᵢ[ℂ] Fibre)

def jointTransport (t : Site k) (a : Site n × ((Site m × C) × A)) : Fibre →ₗᵢ[ℂ] Fibre :=
  (R t a.2.1).comp (T a.2.1.1 (a.1, a.2.2))

/-- The inner averaging step acts first. The two wave scalars multiply
without any renormalization after the paths have been drawn. -/
theorem joint_retained (b c σ ξ : ℝ) :
    retained (jointWeight p r) (jointTransport T R) (c * b) (ξ * σ) =
      (retained r R c ξ).comp (retained p T b σ) := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  rintro ⟨t, l⟩
  suffices h : site t (retained (jointWeight p r) (jointTransport T R) (c * b) (ξ * σ) x) =
      site t (retained r R c ξ (retained p T b σ x)) from congrArg (fun v : Fibre => v l) h
  rw [retained_site, retained_site]
  let f := fun (u : Site n) (j : Site m × C) (i : A) =>
    ((r t j * p j.1 (u, i) : ℝ) : ℂ) • R t j (T j.1 (u, i) (site u x))
  rw [show (∑ a, (jointWeight p r t a : ℂ) • jointTransport T R t a (site a.1 x)) =
    ∑ j : Site m × C, ∑ a : Site n × A, f a.1 j a.2 from path_order f]
  simp only [f, retained_site, map_smul, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  simp only [smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  ring

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.path_order
#print axioms XuGap.Sprint07.Actual.jointWeight
#print axioms XuGap.Sprint07.Actual.joint_nonneg
#print axioms XuGap.Sprint07.Actual.joint_row
#print axioms XuGap.Sprint07.Actual.joint_column
#print axioms XuGap.Sprint07.Actual.jointTransport
#print axioms XuGap.Sprint07.Actual.joint_retained
