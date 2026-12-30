import WaveSlots

/-! In the full site-spin-color kernel, every nonzero momentum component vanishes. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

abbrev fiber (a : Slot) (s : Axis → Bool) (k : Site N) :=
  column a (mixedF N s) k

theorem fiber_H (U : Bkg N) (a : Slot) (s : Axis → Bool) (h : acts U a s)
    (k : Site N) :
    (rotated axes U).H * fiber a s k = fiber a s k * (atom (mixedMomentum s k)).H := by
  apply across_kernel
  · apply column_shift U a s h
    intro x i
    simp only [mixedF,Matrix.diagonal_mul]
    exact mixed_column s k x i
  · intro i
    exact column_spin a (mixedF N s) k (gammaOp i)
  exact column_spin a (mixedF N s) k grading

theorem no_mode (U : Bkg N) (cap : PlaqBound matter U (1/60)) (a : Slot)
    (s : Axis → Bool) (h : acts U a s) (k : Site N) (hp : mixedMomentum s k ≠ 0)
    (v : Model N → ℂ) (hv : (rotated axes U).overlap *ᵥ v = 0) :
    (fiber a s k)ᴴ *ᵥ v = 0 := by
  have e := read_overlap _ _ _ (pauli_safe U cap) (atom_safe _) (fiber_H U a s h k)
    (column_spin a (mixedF N s) k grading)
  apply symbol_injective _ (mixed_zone s k) hp
  rw [Matrix.mulVec_mulVec,e,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

theorem no_color (U : Bkg N) (cap : PlaqBound matter U (1/60)) (a : Slot)
    (s : Axis → Bool) (h : acts U a s) (hs : ∃ i, s i = true)
    (v : Model N → ℂ) (hv : (rotated axes U).overlap *ᵥ v = 0) :
    ∀ x j, v (x,j,a) = 0 :=
  complete_color a (mixedF N s) v (fun k => no_mode U cap a s h k (mixed_nonzero s hs k) v hv)

theorem no_kernel (U : Bkg N) (cap : PlaqBound matter U (1/60))
    (masks : Slot → Axis → Bool)
    (h : ∀ a, acts U a (masks a)) (hs : ∀ a, ∃ i, masks a i = true) :
    kernelDim U 0 = 0 := by
  have ker : LinearMap.ker (Matrix.mulVecLin (rotated axes U).overlap) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    funext ⟨x,j,a⟩
    exact no_color U cap a _ (h a) (hs a) v hv x j
  rw [kernelDim,zero_smul,sub_zero,ker]
  simp

#print axioms fiber_H
#print axioms no_mode
#print axioms no_color
#print axioms no_kernel
end Actual1655.EvenFlux
