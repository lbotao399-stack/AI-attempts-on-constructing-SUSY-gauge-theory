import XuGap.Sprint103CommonVacuum

/-! Literal finite logarithms of normalized integrals. No continuity of the
Euler reading or estimate for the inverse is required. -/
noncomputable section
namespace XuGap.Sprint170
open Finset XuGap.Sprint103
variable {A I F : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup F]

/-- For u = 1 + nilpotent, stop at any index killing (1-u)^d. -/
def finiteLog (d : ℕ) (u : A) : A :=
  -∑ k ∈ range d, ((k : ℚ) + 1)⁻¹ • (1 - u)^(k+1)

variable (E : A →ₗ[ℚ] A) (rule : ∀ x y, E (x*y) = E x * y + x * E y)
include rule

theorem euler_power (x : A) (k : ℕ) :
    E (x^(k+1)) = ((k : ℚ) + 1) • (x^k * E x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x (k+1), rule, ih, smul_mul_assoc, Nat.cast_succ,
        add_smul ((k : ℚ) + 1) 1, one_smul]
    congr 2
    ring

theorem euler_log {u v : A} {d : ℕ} (hu : (1-u)^d = 0) (hv : u*v = 1) :
    E (finiteLog d u) = E u * v := by
  have h1 : E 1 = 0 := by
    have h := rule 1 1
    simpa using h
  have hg : u * (∑ i ∈ range d, (1-u)^i) = 1 := by
    simpa only [neg_sub, add_sub_cancel] using
      (quotient_inverse (x := u-1) (d := d) (by rwa [neg_sub]))
  have he : (∑ i ∈ range d, (1-u)^i) = v := by
    calc
      _ = (u*v) * ∑ i ∈ range d, (1-u)^i := by rw [hv, one_mul]
      _ = v * (u * ∑ i ∈ range d, (1-u)^i) := by ring
      _ = v := by rw [hg, mul_one]
  unfold finiteLog
  rw [map_neg, map_sum, ← he, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro k _
  rw [map_smul, euler_power E rule, inv_smul_smul₀ (by positivity : (k : ℚ) + 1 ≠ 0),
    map_sub, h1]
  ring

/-- ungrade restores each positive-degree coefficient by dividing by
its own degree. obs can include weighting, reporting signs and projections.
The hypotheses concern the algebra and the common integrated vacuum only. -/
theorem log_change
    (obs ungrade : A →+ F) (decode : ∀ x, ungrade (E x) = obs x)
    (w : I → A) (S : Finset I) (hw : ∀ i ∈ S, w i * w i = 0)
    (hom : ∀ i ∈ S, ∃ k : ℕ, E (w i) = k • w i)
    {M Z z : A} {d : ℕ} (hz : Z * z = 1) (hn : (1 - M*z)^d = 0)
    (hp : (1 - factor w S * (M*z))^d = 0) :
    obs (finiteLog d (factor w S * (M*z))) - obs (finiteLog d (M*z)) =
      obs (∑ i ∈ S, w i) := by
  let Q := z * ∑ i ∈ range d, (1-M*z)^i
  have hm : M * Q = 1 := by
    unfold Q
    rw [← mul_assoc]
    simpa only [neg_sub, add_sub_cancel] using
      (quotient_inverse (x := M*z-1) (d := d) (by rwa [neg_sub]))
  have he (i : I) (hi : i ∈ S) : E (w i) * w i = 0 := by
    obtain ⟨k,hk⟩ := hom i hi
    rw [hk, smul_mul_assoc, hw i hi, smul_zero]
  obtain ⟨hu, hd⟩ := same_vacuum E.toAddMonoidHom rule w S hw he hm hz
  have hi : M*z * (Q*Z) = 1 := by
    calc
      _ = (M*Q)*(Z*z) := by ring
      _ = 1 := by rw [hm, hz, one_mul]
  rw [← decode, ← decode, ← decode, euler_log E rule hp hu,
    euler_log E rule hn hi, ← map_sub, map_sum E]
  exact congrArg ungrade hd

end XuGap.Sprint170
end

#print axioms XuGap.Sprint170.euler_power
#print axioms XuGap.Sprint170.euler_log
#print axioms XuGap.Sprint170.log_change
