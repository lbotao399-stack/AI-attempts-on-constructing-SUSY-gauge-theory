import ChargeLimit.Periodic.Free

/-! Bounds on both placements of the gradient weight and on the Maxwell part at the cold point. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
namespace Probe
variable (p : Probe)

lemma grad_norm (hh : 0 < h) :
    ‖p.R 0 * p.Aₛ h‖ ≤ 4 ∧ ‖p.Aᵥ h * p.R 0‖ ≤ 4 := by
  rw [Aₛ,Aᵥ,gradient_zero,right,left]
  simp only [Equiv.refl_apply]
  suffices ∀ k : Lattice p.N, ∀ a : Pol, ∀ b : Sc,
      ‖((weight h (momentum k):ℂ)⁻¹ •
        (of fun i _ => -diff 1 (momentum k) i : Mat Pol Sc)) a b‖ ≤ 1 by
    have ht := (slot_bound (Equiv.refl _) zero_le_one this).trans_eq
      (by norm_num [Pol,Sc] : (Fintype.card Pol:ℝ) * (Fintype.card Sc * 1) = 4)
    exact ⟨ht,ht⟩
  intro k a b
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_weight hh,of_apply,norm_neg,
    inv_mul_le_iff₀ (weight_pos hh _),mul_one]
  exact diff_le _ _ _

lemma weighted_maxwell (hh : 0 < h) (u : Space) (a b : Pol) :
    ‖((denom 1 h u:ℂ)⁻¹ • maxwell 1 u) a b‖ ≤ 2 := by
  have hl := lap_nonnegative 1 u
  have hn := (safe hh u).pos
  have h1 : ‖(1:Mat Pol Pol) a b‖ ≤ 1 := by simp only [one_apply]; split <;> simp
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hn,inv_mul_le_iff₀ hn,maxwell,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,denom]
  nlinarith [outer_le u a b]

lemma wilson_norm (hh : 0 < h) : ‖p.Aᵥ h * p.W 0 * p.Aᵥ h‖ ≤ 32 := by
  rw [Aᵥ,wilson_zero,flat_sandwich]
  exact (slot_bound (Equiv.refl _) (by norm_num)
    (fun k a b => weighted_maxwell hh (momentum k) a b)).trans_eq (by norm_num [Pol])

end Probe

end ChargeLimit.VectorLoop.WindowBound
