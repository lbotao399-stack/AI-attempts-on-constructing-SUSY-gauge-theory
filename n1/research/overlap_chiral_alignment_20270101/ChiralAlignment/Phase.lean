import ChiralAlignment.History

/-! Transfer the detection and independence conclusions to names with arbitrary fixed nonzero normalizations. The coefficients are independent of the selection. -/

noncomputable section

open Filter Topology Set Function
open Complex GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

variable {T : Theory} {F : Frame freeM T} {p m : T.dim 6} {a b : ℂ}

theorem rescale {u : T.dim 6} (k : b ≠ 0) (s : Seen F 1 pick u) :
    Seen F 1 pick (b • u) := by
  obtain ⟨ε,p,h⟩ := s
  refine ⟨ε,p,h.mono fun i g => ?_⟩
  rw [map_smul,map_smul,map_smul,norm_smul,norm_smul,mul_left_comm]
  exact mul_lt_mul_of_pos_left g (norm_pos_iff.mpr k)

theorem phase (u : a ≠ 0) (v : b ≠ 0) (k : Axis F (a⁻¹ • p) (b⁻¹ • m)) :
    Axis F p m := by
  intro z
  have e := rescale v (k (b⁻¹ * z * a))
  rwa [mul_smul,mul_smul,smul_sub,smul_inv_smul₀ v,smul_inv_smul₀ u,
    smul_inv_smul₀ v] at e

theorem rank (u : a ≠ 0) (v : b ≠ 0) (k : History F (a⁻¹ • p) (b⁻¹ • m))
    {r t : ℂ} (h : r • (p:T.L) + t • (m:T.L) = 0) : r = 0 ∧ t = 0 := by
  have e := rank_of_history k (a := r*a) (b := t*b) (by
    rw [Submodule.coe_smul,Submodule.coe_smul,mul_smul,mul_smul,smul_inv_smul₀ u,
      smul_inv_smul₀ v]
    exact h)
  exact ⟨(mul_eq_zero.mp e.1).resolve_right u,(mul_eq_zero.mp e.2).resolve_right v⟩

end ChiralAlignment

#print axioms ChiralAlignment.rescale
#print axioms ChiralAlignment.phase
#print axioms ChiralAlignment.rank
