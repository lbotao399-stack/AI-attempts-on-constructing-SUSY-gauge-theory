import ChargeLimit.FermiGeometric

/-! Counting the full torus of labels without a limiting integral or a restriction on parity. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

lemma box_sum (N : ℕ+) : (∑ k : Lattice N, (box k)⁻¹) ≤ 256 * (N.val:ℝ)^2 := by
  have h := Fintype.prod_sum (κ:=fun _ : Fin 4 => ZMod N.val)
    (fun _ x => strip x)
  have he : (∑ k : Lattice N, (box k)⁻¹) = (∑ x : ZMod N.val, strip x)^4 := by
    simpa only [box,strip,Finset.prod_inv_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin] using h.symm
  rw [he]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => (strip_pos x).le)
    (strip_sum N.val) 4).trans_eq ?_
  rw [mul_pow,show (4:ℕ) = 2*2 by decide,pow_mul (Real.sqrt _),Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

end ChargeLimit.Propagator
