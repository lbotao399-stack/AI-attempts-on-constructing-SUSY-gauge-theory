import ChargeLimit.GHPhases

/-! At zero transfer the Wilson face multiplier factors into two conjugate rotations, so the entire face sees the shifted momentum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open Complex (I)
open RealWave (R W G Q link corners energy)
variable {p q : Fin 4} {x y : ℂ}

lemma rot_star (c : Root) (t : ℝ) (hx : star x = x) :
    star (rot c t x) = Complex.exp (-((charge c:ℂ)*I * (angle t*x))) := by
  rw [Complex.star_def] at hx
  rw [rot,Complex.star_def,← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,hx,angle,mul_neg,neg_mul]

lemma factor_eq (c : Root) (i m n p q : Fin 4) (t : ℝ) :
    multiplier (charge c) i 1 0 m n p q (angle t) 0 =
      star (rot c t (transport i 1 0 m n p)) * rot c t (transport i 1 0 m n q) := by
  rw [rot_star c t (star_transport ..),rot,← Complex.exp_add]
  have h : phase i 1 0 m n = 0 := by simp [phase,transport_eq]
  simp only [multiplier,wave,factor,h,mul_zero,zero_mul,add_zero,Complex.cos_zero,
    Complex.sin_zero,sub_zero,mul_one,turn]
  congr 1
  ring

lemma kernel_eq (c : Root) (i : Fin 4) (t : ℝ) (u : Space) (a b m n : Fin 4) :
    kernel (charge c) i 1 u u 0 a b m n (angle t) 0 =
      kernel (charge c) i 1 (shift c i t u) (shift c i t u) 0 a b m n 0 0 := by
  unfold kernel
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [factor_eq,leg_eq,leg_eq,star_mul']
  simp only [multiplier,wave,factor,zero_mul,zero_add,mul_zero,Complex.exp_zero,
    Complex.cos_zero,Complex.sin_zero,sub_zero,mul_one]
  ring

theorem wilson_shift (c : Root) (i : Fin 4) (t h : ℝ) (u : Space) (a b : Fin 4) :
    wilsonEntry c i 1 u u 0 a b (angle t) 0 =
      (wilson (charge c) i).base 1 h (shift c i t u) a b := by
  have he := (wilson_entries c i 1 h (shift c i t u) 0 a b).1
  simp only [Complex.ofReal_one,one_pow,one_mul,entry_eq,entry,kernel_eq] at he ⊢
  exact he

end ChargeLimit.VectorLoop.Holonomy
