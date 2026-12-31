import Recon.Stmt.QuarterMap

/-! A spin basis change in the free associative algebra. The two slots keep their order. -/

noncomputable section

open Filter Topology Set Function
open Matrix LatticeGap Recon.Quarter XuGap.ActualFiniteSU2OverlapU01
namespace MassScalar

abbrev Tensor := Matrix (Fin 4) (Fin 4) ℂ

def slot (a : Fin 3) (α : Fin 4) : Raw := FreeAlgebra.ι ℂ (Letter.gluino [] α, a)

def pair (A : Tensor) (x : Fin 4 → Raw) : Raw := ∑ i, ∑ j, A i j • (x i * x j)

theorem congruence (A S : Tensor) (x : Fin 4 → Raw) :
    pair A (fun i => ∑ k, S i k • x k) = pair (Sᵀ * A * S) x := by
  have rearrange (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Raw) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ j, ∑ i, f i j k l := by
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [pair, Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum, Finset.sum_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [rearrange, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

theorem quarter_slot (ρ σ : Fin 4) (a : Fin 3) (α : Fin 4) :
    quarter ρ σ (slot a α) = ∑ β, spinT ρ σ α β • slot a β := by
  simp only [slot, quarter_ι, qFactor, LatticeDag.Symmetry.sign, List.count_nil,
    pow_zero, one_smul, List.map_nil]

theorem quarter_pair (ρ σ : Fin 4) (A : Tensor) (a : Fin 3) :
    quarter ρ σ (pair A (slot a)) =
      pair ((spinT ρ σ)ᵀ * A * spinT ρ σ) (slot a) := by
  rw [← congruence]
  simp only [pair, map_sum, map_smul, map_mul, quarter_slot]

end MassScalar

#print axioms MassScalar.congruence
#print axioms MassScalar.quarter_slot
#print axioms MassScalar.quarter_pair
