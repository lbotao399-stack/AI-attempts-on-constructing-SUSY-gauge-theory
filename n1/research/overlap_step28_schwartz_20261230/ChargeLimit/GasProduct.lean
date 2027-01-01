import ChargeLimit.GasActivity

/-! Log amplitudes at the actual minimum, uniformly for all free-link fluctuations in the inner box. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

open LogDet (speed)
variable {M : ℝ}

open Asymptotic (Phase form)

open Fluctuation (amplitude)

lemma face_count (N : ℕ+) : ((faces N).card:ℝ) ≤ 6 * (Gibbs.m N:ℝ) := by
  have h : (faces N).card ≤ 6 * Gibbs.m N := by
    refine (Finset.card_le_univ _).trans ?_
    simp only [Face,Fintype.card_prod,TreeHaar.card_sites,Fintype.card_fin,Gibbs.m,
      TreeHaar.card_free,PNat.mul_coe,show (2:ℕ+).val = 2 by rfl,mul_pow]
    omega
  exact_mod_cast h

lemma amplitude_product (hc : IsCutoff c) (he : Chart.field X = fill V (center V)) (u : U N) :
    amplitude c V (put u) = ∏ p ∈ faces N, activity c (readL p X,grab p u) := by
  rw [amplitude,Laplace.prefactor,Laplace.weight_eq 0 hc,zero_mul,Real.exp_zero,one_mul,
    ← full_field,← he,← field]
  rfl

lemma amplitude_bound (hc : IsCutoff c) (h : Active c r M) (hm : 0 < M)
    (he : Chart.field X = fill V (center V)) (hx : ‖X‖ ≤ r) (hu : ‖u‖ ≤ r) :
    0 < amplitude c V (put u) ∧
    |Real.log (amplitude c V (put u)) - Real.log (amplitude c V 1)| ≤
       6 * M * (Gibbs.m N:ℝ) * ‖u‖ := by
  have hh (p : Face N) (w : U N) (hw : ‖w‖ ≤ r) := h (readL p X) (grab p w)
    ((Chart.read_le p X).trans hx) ((grab_le p w).trans hw)
  have h0 : ‖(0:U N)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg _).trans hu
  rw [amplitude_product hc he,← LocalHaar.put_zero (E:=Free N),amplitude_product hc he]
  refine ⟨Finset.prod_pos (fun p _ => (hh p u hu).1),?_⟩
  rw [Real.log_prod (fun p _ => (hh p u hu).1.ne'),Real.log_prod (fun p _ => (hh p 0 h0).1.ne'),
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _p ∈ faces N, M * ‖u‖ := by
      apply Finset.sum_le_sum
      intro p _
      rw [map_zero]
      exact (hh p u hu).2.trans (mul_le_mul_of_nonneg_left (grab_le p u) hm.le)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (face_count N)
        (by positivity : 0 ≤ M * ‖u‖)).trans_eq (by ring)

end ChargeLimit.FreeHessian
