import PmvCone
import Recon.Proof.HeatCalculus

/-!
# Unnormalized dilation and its cone multiplier
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {T : Theory} {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

def fourth (r : ℝ) : ℂ := ((r ^ 4 : ℝ) : ℂ)

def dilate (r : ℝ) (g : Test) : Test :=
  if hr : 0 < r then fourth r • GoT.Point.scale r⁻¹ (inv_pos.mpr hr).ne' g else g

theorem at_scale {r : ℝ} (hr : 0 < r) (g : Test) (x : E4) :
    dilate r g (r • x) = g x := by
  rw [dilate,dif_pos hr,GoT.smul_apply,GoT.Point.scale_apply,inv_smul_smul₀ hr.ne',
    smul_eq_mul,← mul_assoc,fourth,← Complex.ofReal_mul,inv_pow,mul_inv_cancel₀
      (pow_ne_zero 4 hr.ne'),Complex.ofReal_one,one_mul]

theorem scaled_symbol {r : ℝ} (hr : 0 < r) (g : Test) (p : E4) :
    PoincareRep.symbol (dilate r g) p = fourth r * PoincareRep.symbol g (r • p) := by
  rw [dilate,dif_pos hr,Heat.symbol_smul,GoT.Point.scale_symbol _ (inv_pos.mpr hr),inv_inv]

theorem cone_scale {r : ℝ} (hr : 0 < r) {p : E4} (hp : p ∈ forwardCone) :
    r • p ∈ forwardCone := by
  refine ⟨?_,?_⟩
  · simpa only [PiLp.smul_apply,smul_eq_mul] using mul_nonneg hr.le hp.1
  · simp only [spaceSq,PiLp.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hp.2 (sq_nonneg _)

theorem cone_symbol (hk : IsHeat κ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (p : E4) (hp : p ∈ forwardCone) :
    PoincareRep.symbol (dilate r (κ t)) p =
      PoincareRep.symbol (fourth r • κ (r*t)) p := by
  obtain ⟨β,hβ,u⟩ := hk
  rw [scaled_symbol hr,Heat.symbol_smul,u t ht,u _ (mul_pos hr ht),hβ _ (cone_scale hr hp),hβ _ hp,
    PiLp.smul_apply,smul_eq_mul,mul_left_comm t r,mul_assoc]

#print axioms PointProfiles.fourth
#print axioms PointProfiles.dilate
#print axioms PointProfiles.at_scale
#print axioms PointProfiles.scaled_symbol
#print axioms PointProfiles.cone_scale
#print axioms PointProfiles.cone_symbol
end PointProfiles
