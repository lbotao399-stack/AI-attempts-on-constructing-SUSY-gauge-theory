import ThtClaim
import Recon.Proof.HeatCalculus

/-!
# Uniform cone bound for translated heat kernels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

def length (a : E4) : ℝ := |a 0| + ∑ i : Fin 3, |a i.succ|

theorem phase_bound (a : E4) {p : E4} (hp : p ∈ forwardCone) :
    |a 0 * p 0 - ∑ i : Fin 3, a i.succ * p i.succ| ≤ length a * p 0 := by
  have h (i : Fin 3) : |p i.succ| ≤ p 0 := by
    have b : p i.succ ^ 2 ≤ spaceSq p :=
      Finset.single_le_sum (f := fun j : Fin 3 => p j.succ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact (sq_le_sq.mp (b.trans hp.2)).trans_eq (abs_of_nonneg hp.1)
  rw [length,add_mul,Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hp.1]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem phase_heat {κ : ℝ → Test} (hk : Recon.IsHeat κ) {t : ℝ} (ht : 0 < t)
    (a : E4) (p : E4) (hp : p ∈ forwardCone) :
    ‖PoincareRep.symbol (SchwartzMap.compSubConstCLM ℂ a (κ t) - κ t) p‖ ≤
      length a * (1 / t) := by
  obtain ⟨β,hβ,hκ⟩ := hk
  have hs : PoincareRep.symbol (κ t) p = ((Real.exp (-(t * p 0)) : ℝ) : ℂ) := by
    rw [hκ t ht,hβ p hp,one_mul,Complex.ofReal_exp,Complex.ofReal_neg]
  rw [Band.symbol_sub,Recon.symbol_tr,← sub_one_mul,hs,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have h := @Real.norm_exp_I_mul_ofReal_sub_one_le
    (a 0 * p 0 - ∑ i : Fin 3, a i.succ * p i.succ)
  rw [Real.norm_eq_abs] at h
  refine (mul_le_mul_of_nonneg_right (h.trans (phase_bound a hp)) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Recon.Heat.lin_exp_le ht _) (by unfold length; positivity)

#print axioms HeatLimit.length
#print axioms HeatLimit.phase_bound
#print axioms HeatLimit.phase_heat
end HeatLimit
