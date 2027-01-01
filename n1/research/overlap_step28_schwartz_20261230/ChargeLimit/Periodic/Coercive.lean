import ChargeLimit.Periodic.Weight

/-! A lower bound on the transverse eigenvalue at every nonzero mass and a uniform weighted bound on the free inverse. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K L : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}

lemma safe (hh : 0 < h) (u : Space) : Safe 1 h u := Or.inl hh.ne'

theorem coercive (hh : 0 < h) (u : Space) :
    denom 1 h u ≤ 8 * transverse 1 h u := by
  have hl := lap_nonnegative 1 u
  have hn := (safe hh u).pos
  have hp := fraction_nn 1 h u
  by_cases e : h^2 ≤ lap 1 u
  · rw [transverse,denom]
    nlinarith [mul_nonneg (sq_nonneg h) (pow_nonneg hp 3)]
  have hf : 1 / 2 ≤ fraction 1 h u := by
    rw [fraction,le_div_iff₀ hn,denom]
    linarith
  have hc := pow_le_pow_left₀ (by norm_num) hf 3
  rw [transverse,denom]
  nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg h)]

lemma correction (hh : 0 < h) (u : Space) (i j : Fin 4) :
    ‖((longitudinal 1 h u : ℂ) / parallelMass 1 h u) * outer 1 u i j‖ ≤ 1 := by
  have hp := (safe hh u).parallel_pos
  have hl := longitudinal_nn 1 h u
  rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hl,abs_of_pos hp,div_mul_eq_mul_div,div_le_one hp,parallelMass]
  exact (mul_le_mul_of_nonneg_left (outer_le _ _ _) hl).trans
    (le_add_of_nonneg_left (safe hh u).transverse_pos.le)

lemma inv_price (hh : 0 < h) (u : Space) (i j : Fin 4) :
    ‖(denom 1 h u:ℂ) * vectorInv 1 h u i j‖ ≤ 16 := by
  have hs := safe hh u
  have ht := hs.transverse_pos
  have h1 : ‖(1:Mat Pol Pol) i j‖ ≤ 1 := by simp only [one_apply]; split <;> simp
  simp only [vectorInv,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  rw [← mul_assoc,norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs.pos,abs_of_pos ht,← div_eq_mul_inv]
  have h2 := (norm_sub_le _ _).trans (add_le_add h1 (correction hh u i j))
  have h3 : denom 1 h u / transverse 1 h u ≤ 8 := (div_le_iff₀ ht).mpr (coercive hh u)
  exact (mul_le_mul h3 h2 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

end ChargeLimit.VectorLoop.WindowBound
