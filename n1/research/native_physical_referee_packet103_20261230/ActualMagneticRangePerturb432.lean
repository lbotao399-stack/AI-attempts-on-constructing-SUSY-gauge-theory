import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic
noncomputable section
open scoped InnerProductSpace
namespace ActualMagneticRangePerturb432

/-- Direct lower on the actual perturbed occupied range, no arbitrary
choice of basis or inverse projection.  Closeness δ is the actual
physical full-path/stationary source. -/
theorem actual_range_gap {q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r]
    (Hflat F : EuclideanSpace ℂ q →ₗ[ℂ] EuclideanSpace ℂ q)
    (Pplus : EuclideanSpace ℂ q →ₗ[ℂ] EuclideanSpace ℂ r)
    (g δ : ℝ) (hg : 0<g) (hg1 : g≤1) (_hδ : 0≤δ) (hsmall : δ≤g/4)
    (hH : ∀ z,Hflat (Hflat z)=Hflat z)
    (hP : ∀ z,‖Pplus z‖≤‖z‖)
    (hOld : ∀ z,Hflat z=z → g*‖z‖≤‖Pplus z‖)
    (hDiff : ∀ z,‖F z-Hflat z‖≤δ*‖z‖) :
    ∀ z,F z=z → (g/2)*‖z‖≤‖Pplus z‖ := by
  intro z hz
  have hd := hDiff z
  rw [hz] at hd
  have h1 : (1-δ)*‖z‖≤‖Hflat z‖ := by
    have he := norm_add_le (z-Hflat z) (Hflat z)
    rw [sub_add_cancel] at he
    rw [sub_mul,one_mul]
    linarith
  have h2 : ‖Pplus (Hflat z)‖≤‖Pplus z‖+δ*‖z‖ := by
    have h := norm_sub_le (Pplus z) (Pplus (z-Hflat z))
    rw [map_sub] at h
    have he : Pplus z-(Pplus z-Pplus (Hflat z))=Pplus (Hflat z) := by abel
    rw [he] at h
    have hp := (hP (z-Hflat z)).trans hd
    rw [map_sub] at hp
    linarith
  have h3 := (mul_le_mul_of_nonneg_left h1 hg.le).trans
    ((hOld (Hflat z) (hH z)).trans h2)
  have h4 : g*(1-δ)-δ≥g/2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg z)
  nlinarith

/-- Literal shifted stationary column J=(1+C0)W_H, actual B read
after the same F perturbed range. Combine actual range gap with
orthogonal displacement to remove a separate hSing premise. -/
theorem actual_plus_block_gap {q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r]
    (Hflat F C0 : EuclideanSpace ℂ q →ₗ[ℂ] EuclideanSpace ℂ q)
    (W : EuclideanSpace ℂ r →ₗ[ℂ] EuclideanSpace ℂ q)
    (Pplus : EuclideanSpace ℂ q →ₗ[ℂ] EuclideanSpace ℂ r)
    (B : Matrix r r ℂ)
    (g δ : ℝ) (hg : 0<g) (hg1 : g≤1) (hδ : 0≤δ) (hsmall : δ≤g/4)
    (hH : ∀ z,Hflat (Hflat z)=Hflat z)
    (hP : ∀ z,‖Pplus z‖≤‖z‖)
    (hOld : ∀ z,Hflat z=z → g*‖z‖≤‖Pplus z‖)
    (hDiff : ∀ z,‖F z-Hflat z‖≤δ*‖z‖)
    (hW : ∀ v,‖W v‖=‖v‖)
    (hOrth : ∀ v,⟪W v,C0 (W v)⟫_ℂ=0)
    (hRange : ∀ v,F (W v+C0 (W v))=W v+C0 (W v))
    (hB : ∀ v, Matrix.toEuclideanLin B v=Pplus (W v+C0 (W v))) :
    ∀ v,(g/2)*‖v‖≤‖Matrix.toEuclideanLin B v‖ := by
  intro v
  have hN : ‖v‖≤‖W v+C0 (W v)‖ := by
    have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (W v) (C0 (W v)) (hOrth v)
    rw [hW v] at he
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp only [pow_two]; rw [he]; nlinarith [sq_nonneg ‖C0 (W v)‖])
  rw [hB]
  calc
    _≤(g/2)*‖W v+C0 (W v)‖:=mul_le_mul_of_nonneg_left hN (by positivity)
    _≤_:=actual_range_gap Hflat F Pplus g δ hg hg1 hδ hsmall hH hP hOld hDiff _ (hRange v)

end ActualMagneticRangePerturb432
#print axioms ActualMagneticRangePerturb432.actual_range_gap
#print axioms ActualMagneticRangePerturb432.actual_plus_block_gap

