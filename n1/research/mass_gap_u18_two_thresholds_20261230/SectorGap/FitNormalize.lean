import SectorGap.FitMax

/-!
# Coordinate and spectator observations in a common unit ball

At one scale R bounds the coefficients and t bounds the error in a
single spectator reading. Scaling removes both constants from the
minor inequality. Each coordinate then counts as one extra observation.
-/

noncomputable section
namespace SectorGap.Fit
open Metric

variable {I : Type*} {d : ℕ}

def normalize (R t : ℝ) (w : Row d) : Row d :=
  ((t : ℂ)⁻¹ * w.1, fun k => (t : ℂ)⁻¹ * (R : ℂ) * w.2 k)

def augment (R : ℝ) (cost : I → ℝ) (u : I → Row d) : I ⊕ Fin d → Row d :=
  Sum.elim (fun i => normalize R (cost i) (u i)) coord

theorem normalize_error (R : ℝ) {t : ℝ} (ht : 0 < t) (w : Row d) (v : Coeff d)
    (L : ℝ) : error (normalize R t w) v ≤ L ↔ error w ((R : ℂ) • v) ≤ L * t := by
  have eq : predict (normalize R t w) v = (t : ℂ)⁻¹ * predict w ((R : ℂ) • v) := by
    simp only [normalize,predict,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [error,eq]
  change ‖(t : ℂ)⁻¹ * w.1 - _‖ ≤ L ↔ _
  rw [← mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le,
    inv_mul_le_iff₀ ht,mul_comm t]
  rfl

theorem augment_iff {R : ℝ} (hr : 0 < R) {cost : I → ℝ} (ht : ∀ i, 0 < cost i)
    (u : I → Row d) (v : Coeff d) {L : ℝ} (hl : 0 ≤ L) :
    (∀ i, error (augment R cost u i) v ≤ L) ↔
    (R : ℂ) • v ∈ closedBall (0 : Coeff d) (L * R) ∧
      ∀ i, error (u i) ((R : ℂ) • v) ≤ L * cost i := by
  rw [mem_closedBall,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    mul_comm R,mul_le_mul_iff_of_pos_right hr,pi_norm_le_iff_of_nonneg hl]
  constructor
  · intro h
    refine ⟨fun k => ?_,fun i => (normalize_error R (ht i) (u i) v L).mp (h (.inl i))⟩
    rw [← error_coord]
    exact h (.inr k)
  · rintro ⟨a,b⟩ (i | k)
    · exact (normalize_error R (ht i) (u i) v L).mpr (b i)
    · exact (error_coord v k).trans_le (a k)

theorem compatible_of_fit {R : ℝ} (hr : 0 < R) {cost : I → ℝ} (ht : ∀ i, 0 < cost i)
    {u : I → Row d} {c : Coeff d} (hc : c ∈ closedBall (0 : Coeff d) R)
    (fit : ∀ i, error (u i) c ≤ cost i) :
    Compatible (augment R cost u) := by
  let v := (R : ℂ)⁻¹ • c
  have eq : (R : ℂ) • v = c := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne') _
  have good : ∀ i, error (augment R cost u i) v ≤ 1 := by
    rw [augment_iff hr ht u v zero_le_one,eq,one_mul]
    exact ⟨hc,fun i => by rw [one_mul]; exact fit i⟩
  exact fun a j => gap_le _ _ v (fun i => good (a i)) (good j)

#print axioms SectorGap.Fit.normalize_error
#print axioms SectorGap.Fit.augment_iff
#print axioms SectorGap.Fit.compatible_of_fit
end SectorGap.Fit
