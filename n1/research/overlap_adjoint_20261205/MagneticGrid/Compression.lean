import RegulatorProfile
import XuGap.MagneticPairAlgebra947

/-!
# The lower bound for a pair of actual lattice compressions

The site inner product is antilinear in its first argument. For
each of the two profiles evaluate its compression on the actual
linear combination b u - z v - w v' of zero columns. Here v' is
the partner of v and z,w are the two weighted Fourier coefficients.
Only a bound on the zero space is needed.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def weight (f : ι → ℝ) (u : ι → E) : ℝ := ∑ i, f i * ‖u i‖^2

def coeff (f : ι → ℝ) (u v : ι → E) : ℂ := ∑ i, (f i:ℂ) * ⟪u i,v i⟫_ℂ

theorem weight_self (f : ι → ℝ) (u : ι → E) :
    coeff f u u = (weight f u : ℂ) := by
  simp [weight, coeff, inner_self_eq_norm_sq_to_K]

omit [InnerProductSpace ℂ E] in
theorem unit_weight (u : ι → E) : weight 1 u = ∑ i, ‖u i‖^2 := by
  simp [weight]

theorem coeff_conj (f : ι → ℝ) (u v : ι → E) :
    star (coeff f u v) = coeff f v u := by
  simp [coeff, inner_conj_symm]

theorem coeff_sub_left (f : ι → ℝ) (u v w : ι → E) :
    coeff f (u-v) w = coeff f u w - coeff f v w := by
  simp [coeff, inner_sub_left, mul_sub, sum_sub_distrib]

theorem coeff_sub_right (f : ι → ℝ) (u v w : ι → E) :
    coeff f w (u-v) = coeff f w u - coeff f w v := by
  simp [coeff, inner_sub_right, mul_sub, sum_sub_distrib]

theorem coeff_mul_left (f : ι → ℝ) (u v : ι → E) (z : ℂ) :
    coeff f (z • u) v = star z * coeff f u v := by
  simp only [coeff, Pi.smul_apply, inner_smul_left, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem coeff_mul_right (f : ι → ℝ) (u v : ι → E) (z : ℂ) :
    coeff f u (z • v) = z * coeff f u v := by
  simp only [coeff, Pi.smul_apply, inner_smul_right, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem coeff_partner (f : ι → ℝ) (v v' : ι → E)
    (perp : ∀ i, ⟪v i,v' i⟫_ℂ = 0) (iso : ∀ i, ‖v' i‖ = ‖v i‖) :
    coeff f v v' = 0 ∧ weight f v' = weight f v := by
  simp [coeff,weight,perp,iso]

theorem residual_weight (f : ι → ℝ) (u v v' : ι → E)
    (hp : coeff f v v' = 0) (he : weight f v' = weight f v)
    (b : ℝ) (z w : ℂ) :
    weight f ((b:ℂ) • u - z • v - w • v') =
    b^2 * weight f u + (Complex.normSq z + Complex.normSq w) * weight f v -
      2*b*((star z * coeff f v u).re + (star w * coeff f v' u).re) := by
  have hv : coeff f v' v = 0 := by rw [← coeff_conj, hp, star_zero]
  apply Complex.ofReal_injective
  rw [← weight_self]
  simp only [coeff_sub_left, coeff_mul_left, coeff_sub_right, coeff_mul_right]
  simp only [weight_self, hp,
    hv, he, ← coeff_conj f v u, ← coeff_conj f v' u, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.star_def,
    Complex.re_eq_add_conj, Complex.conj_ofReal, Complex.normSq_eq_conj_mul_self, map_mul,
    starRingEnd_self_apply]
  ring

theorem compression_bound (S : Submodule ℂ (ι → E)) (f : ι → ℝ)
    (lower : ∀ a ∈ S, weight 1 a / 8 ≤ weight f a)
    (u v v' : ι → E) (hu : u ∈ S) (hv : v ∈ S) (hv' : v' ∈ S)
    (eu : weight 1 u = 1) (ev : weight 1 v = 1)
    (pu : coeff 1 v u = 0) (pu' : coeff 1 v' u = 0)
    (perp : ∀ i, ⟪v i,v' i⟫_ℂ = 0) (iso : ∀ i, ‖v' i‖ = ‖v i‖) :
    1/8 ≤ weight f u ∧ 1/8 ≤ weight f v ∧
    Complex.normSq (coeff f v u) + Complex.normSq (coeff f v' u) ≤
      (weight f u - 1/8) * weight f v := by
  have ha := lower u hu
  have hb := lower v hv
  rw [eu] at ha
  rw [ev] at hb
  refine ⟨ha,hb,?_⟩
  let b := weight f v
  let z := coeff f v u
  let w := coeff f v' u
  have h := lower _ (S.sub_mem (S.sub_mem (S.smul_mem (b:ℂ) hu) (S.smul_mem z hv))
    (S.smul_mem w hv'))
  obtain ⟨p,q⟩ := coeff_partner f v v' perp iso
  obtain ⟨p',q'⟩ := coeff_partner 1 v v' perp iso
  rw [residual_weight f u v v' p q, residual_weight 1 u v v' p' q',
    pu, pu', eu, ev] at h
  have sq (x : ℂ) : (star x * x).re = Complex.normSq x := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  change 1/8 ≤ b at hb
  change Complex.normSq z + Complex.normSq w ≤ (weight f u - 1/8) * b
  simp only [← show z = coeff f v u from rfl, ← show w = coeff f v' u from rfl,
    ← show b = weight f v from rfl, mul_zero, Complex.zero_re, sq] at h
  apply le_of_mul_le_mul_left _ (show 0 < b by linarith)
  linarith only [h, Complex.normSq_nonneg z, Complex.normSq_nonneg w]

def polarized (f g : ι → ℝ) (u v v' : ι → E) : ℝ :=
  weight f u * weight g v + weight f v * weight g u -
    2 * ((coeff f v u).re * (coeff g v u).re + (coeff f v u).im * (coeff g v u).im +
      (coeff f v' u).re * (coeff g v' u).re + (coeff f v' u).im * (coeff g v' u).im)

theorem pair_bound (S : Submodule ℂ (ι → E)) (f g : ι → ℝ)
    (hf : ∀ a ∈ S, weight 1 a / 8 ≤ weight f a)
    (hg : ∀ a ∈ S, weight 1 a / 8 ≤ weight g a)
    (u v v' : ι → E) (hu : u ∈ S) (hv : v ∈ S) (hv' : v' ∈ S)
    (eu : weight 1 u = 1) (ev : weight 1 v = 1)
    (pu : coeff 1 v u = 0) (pu' : coeff 1 v' u = 0)
    (perp : ∀ i, ⟪v i,v' i⟫_ℂ = 0) (iso : ∀ i, ‖v' i‖ = ‖v i‖) :
    1/32 ≤ polarized f g u v v' := by
  obtain ⟨a,b,x⟩ := compression_bound S f hf u v v' hu hv hv' eu ev pu pu' perp iso
  obtain ⟨c,d,y⟩ := compression_bound S g hg u v v' hu hv hv' eu ev pu pu' perp iso
  have sq (p q : ℂ) :
      p.re^2+p.im^2+q.re^2+q.im^2 = Complex.normSq p + Complex.normSq q := by
    rw [Complex.normSq_apply,Complex.normSq_apply]
    ring
  have h := XuGap.MagneticPair947.paired_mixed_det_nonneg
    (weight f u - 1/8) (weight f v) (weight g u - 1/8) (weight g v)
    (coeff f v u).re (coeff f v u).im (coeff f v' u).re (coeff f v' u).im
    (coeff g v u).re (coeff g v u).im (coeff g v' u).re (coeff g v' u).im
    (sub_nonneg.mpr a) (by linarith) (sub_nonneg.mpr c) (by linarith)
    ((sq _ _).le.trans x) ((sq _ _).le.trans y)
  unfold polarized
  linarith only [h,b,d]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.weight_self
#print axioms XuGap.MagneticGrid.unit_weight
#print axioms XuGap.MagneticGrid.coeff_conj
#print axioms XuGap.MagneticGrid.coeff_sub_left
#print axioms XuGap.MagneticGrid.coeff_sub_right
#print axioms XuGap.MagneticGrid.coeff_mul_left
#print axioms XuGap.MagneticGrid.coeff_mul_right
#print axioms XuGap.MagneticGrid.coeff_partner
#print axioms XuGap.MagneticGrid.residual_weight
#print axioms XuGap.MagneticGrid.compression_bound
#print axioms XuGap.MagneticGrid.pair_bound
