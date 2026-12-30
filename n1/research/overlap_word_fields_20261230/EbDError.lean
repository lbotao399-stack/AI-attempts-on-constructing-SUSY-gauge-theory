import EbDClaim
import EbDSymbol

/-! A forward difference with an explicit O(h) error on every graph seminorm. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues GoT.CalculusLaws
namespace WordShift
variable {T : Theory}

theorem error : ErrorClaim := by
  intro T B h t v
  rw [← err_read B t]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (cone_bound B (err_bdd t.le) t.le (fun _ k => err_le t k)) (norm_nonneg _))

theorem error_energy (B : T.U.BorelCalculus) {h : ℝ} (t : 0 < h) (v : T.U.smooth) (k : ℕ) :
    ‖(T.U.energy k (T.U.energy 1 v - (v + (h : ℂ)⁻¹ • (v - warm B t v))) : T.H)‖ ≤
      h * ‖(T.U.energy 2 (T.U.energy k v) : T.H)‖ := by
  rw [map_sub,map_add,map_smul,map_sub,heat_energy,← sum_energy,Nat.add_comm k 1,sum_energy,
    Submodule.coe_sub,norm_sub_rev,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Submodule.coe_sub]
  exact error B h t (T.U.energy k v)

#print axioms WordShift.error
#print axioms WordShift.error_energy
end WordShift
