import AtClaim
import SzEnd

/-!
# The phase and normalization of the projected vacuum are fixed
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum SectorLInfinity
namespace AtomicSector
variable {T : Theory}

theorem unit : UnitClaim := by
  intro T s P p
  have z : Single T 0 := by
    intro V f g d a v h w k
    simp
  have n : P T.Ω ≠ 0 := fun e => p.nonzero (separating s P 0 p.test z e)
  have j := norm_ne_zero_iff.mpr n
  have r : (‖P T.Ω‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr j
  have f := sent s p.test (x := T.Ω) s.vacuum_trans
  let u : T.U.smooth := (‖P T.Ω‖ : ℂ)⁻¹ • (⟨P T.Ω,smooth_fixed f⟩ : T.U.smooth)
  have q : (u : T.H) = (‖P T.Ω‖ : ℂ)⁻¹ • P T.Ω := rfl
  refine ⟨u,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [q,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ j]
  · intro x
    rw [q,map_smul,f x]
  · have l : P (P T.Ω) = P T.Ω := DFunLike.congr_fun p.idem (T.Ω : T.H)
    rw [q,map_smul,l]
  · rw [q,smul_inv_smul₀ r]
  · intro w h
    apply Subtype.ext
    rw [q]
    exact (inv_smul_smul₀ r (w : T.H)).symm.trans
      (congrArg ((‖P T.Ω‖ : ℂ)⁻¹ • ·) h.value.symm)

#print axioms AtomicSector.unit
end AtomicSector
