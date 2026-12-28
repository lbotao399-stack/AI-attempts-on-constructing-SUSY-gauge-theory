import XuGap.ChiralCount
import XuGap.EvenModes

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Identification with the actual chiral zero modes
-/

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)

def plusModes := LinearMap.ker (r.actualD U).mulVecLin ⊓
  LinearMap.ker (1 - chir (n := r.geometry.n)).mulVecLin

def minusModes := LinearMap.ker (r.actualD U).mulVecLin ⊓
  LinearMap.ker (1 + chir (n := r.geometry.n)).mulVecLin

theorem hermitian_kernel (v : r.slots → ℂ) :
    hermD U *ᵥ v = 0 ↔ r.actualD U *ᵥ v = 0 := by
  rw [fixed_massless_literal,hermD,← Matrix.mulVec_mulVec]
  constructor
  · intro h
    have t := congrArg (fun w => chir (n := r.geometry.n) *ᵥ w) h
    simpa only [Matrix.mulVec_mulVec,← mul_assoc,chir_sq,one_mul,Matrix.mulVec_zero] using t
  · intro h
    rw [h,Matrix.mulVec_zero]

theorem axial_on_kernel (v : r.slots → ℂ) (h : r.actualD U *ᵥ v = 0) :
    axialQ U *ᵥ v = chir *ᵥ v := by
  rw [fixed_massless_literal] at h
  rw [axialQ,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,h,sub_zero]

variable (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem plus_fixed : plusModes r U = LinearMap.ker (1 - axialQ U).mulVecLin := by
  ext v
  simp only [plusModes,Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · rintro ⟨h,t⟩
    rw [axial_on_kernel r U v h]
    exact t
  · intro h
    have t := (hermitian_kernel r U v).mp ((actual_axial U r.beta ha).fixed_vector v h.symm)
    exact ⟨t,h.trans (axial_on_kernel r U v t)⟩

theorem minus_fixed : minusModes r U = LinearMap.ker (1 - -axialQ U).mulVecLin := by
  ext v
  simp only [minusModes,Submodule.mem_inf,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,sub_eq_zero,
    ← eq_neg_iff_add_eq_zero]
  constructor
  · rintro ⟨h,t⟩
    rw [axial_on_kernel r U v h]
    exact t
  · intro h
    have t := (hermitian_kernel r U v).mp
      ((actual_axial U r.beta ha).neg.fixed_vector v (by rw [Matrix.neg_mulVec]; exact h.symm))
    exact ⟨t,h.trans (congrArg Neg.neg (axial_on_kernel r U v t))⟩

theorem plus_even : Even (Module.finrank ℂ (plusModes r U)) := by
  rw [plus_fixed r U ha]
  exact even_symplectic_kernel _ (by rw [star_sub,star_one,axial_star U r.beta ha])
    ((slotSwap _).fixed_sub (slotSwap _).fixed_one (axial_fixed U r.beta ha))

theorem minus_even : Even (Module.finrank ℂ (minusModes r U)) := by
  rw [minus_fixed r U ha]
  exact even_symplectic_kernel _ (by rw [star_sub,star_one,star_neg,axial_star U r.beta ha])
    ((slotSwap _).fixed_sub (slotSwap _).fixed_one
      ((slotSwap _).fixed_neg (axial_fixed U r.beta ha)))

#print axioms XuGap.OriginalMeasure.hermitian_kernel
#print axioms XuGap.OriginalMeasure.axial_on_kernel
#print axioms XuGap.OriginalMeasure.plus_fixed
#print axioms XuGap.OriginalMeasure.minus_fixed
#print axioms XuGap.OriginalMeasure.plus_even
#print axioms XuGap.OriginalMeasure.minus_even

end XuGap.OriginalMeasure
