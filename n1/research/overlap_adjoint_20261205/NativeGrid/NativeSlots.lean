import NativeKernel

/-!
# All physical components and both weighted norms in the reflected frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config Slot Op)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualMagneticGraphBound
open Matrix
variable {n : ℕ} [NeZero n]
def spinLabel : Equiv.Perm (Fin 4) where
  toFun := ![0,3,1,2]
  invFun := ![0,2,3,1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def nativeSlot (n : ℕ) [NeZero n] : Slot n ≃ FullIndex n where
  toFun i := (neutralSite n i.1,i.2.2,spinLabel i.2.1)
  invFun i := ((neutralSite n).symm i.1,spinLabel.symm i.2.2,i.2.1)
  left_inv i := by simp
  right_inv i := by simp

def spinPhase : Fin 4 → ℂ := ![-Complex.I,Complex.I,-1,1]

theorem phase_star (i : Fin 4) : star (spinPhase i) * spinPhase i = 1 := by
  fin_cases i <;> simp [spinPhase,Complex.I_mul_I]

theorem phase_norm (i : Fin 4) : ‖spinPhase i‖ = 1 := by
  fin_cases i <;> simp [spinPhase]

def nativeVector (n : ℕ) [NeZero n] : Fields n →ₗ[ℂ] (FullIndex n → ℂ) where
  toFun v := nativeArray (readField n v)
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

theorem native_energy (v : Fields n) : ∑ i, ‖nativeVector n v i‖^2 = ‖v‖^2 :=
  (array_energy (readField n v)).trans (by rw [LinearIsometry.norm_map])

theorem native_injective (n : ℕ) [NeZero n] : Function.Injective (nativeVector n) := by
  intro v w h
  have e := native_energy (v-w)
  simp [h] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e.symm))

theorem physical_entry (v : Fields n) (i : Slot n) :
    flatten n v i = spinPhase i.2.1 * nativeVector n v (nativeSlot n i) := by
  rcases i with ⟨x,j,k⟩
  change v x k j = spinPhase j * readField n v (neutralSite n x) k (spinLabel j)
  rw [readField_at,readFiber_at]
  have e := congrArg (fun z : XuGap.MagneticSpin947.Spin => z j) (spin_cancel (v x k))
  change toPhysical (fromSpin (v x k)) j = v x k j at e
  rw [←e]
  fin_cases j <;> simp [toPhysical,spinLabel,spinPhase]

def pullMatrix (M : Matrix (FullIndex n) (FullIndex n) ℂ) : Op n :=
  fun i j => spinPhase i.2.1 * M (nativeSlot n i) (nativeSlot n j) * star (spinPhase j.2.1)

def pullWeight (w : FullIndex n → FullIndex n → ℝ) : Slot n → Slot n → ℝ :=
  fun i j => w (nativeSlot n i) (nativeSlot n j)

variable (M N : Matrix (FullIndex n) (FullIndex n) ℂ)

theorem pull_norm (i j : Slot n) :
    ‖pullMatrix M i j‖ = ‖M (nativeSlot n i) (nativeSlot n j)‖ := by
  simp [pullMatrix,norm_mul,phase_norm]

theorem pull_row {w : FullIndex n → FullIndex n → ℝ} {a : ℝ} (h : rowBound w M a) :
    rowBound (pullWeight w) (pullMatrix M) a := by
  intro i
  have e := h (nativeSlot n i)
  rw [←Equiv.sum_comp (nativeSlot n)] at e
  simpa only [pullWeight,pull_norm] using e

theorem pull_col {w : FullIndex n → FullIndex n → ℝ} {a : ℝ} (h : colBound w M a) :
    colBound (pullWeight w) (pullMatrix M) a := by
  intro j
  have e := h (nativeSlot n j)
  rw [←Equiv.sum_comp (nativeSlot n)] at e
  simpa only [pullWeight,pull_norm] using e

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.phase_star
#print axioms XuGap.MagneticGrid.phase_norm
#print axioms XuGap.MagneticGrid.native_energy
#print axioms XuGap.MagneticGrid.native_injective
#print axioms XuGap.MagneticGrid.physical_entry
#print axioms XuGap.MagneticGrid.pull_norm
#print axioms XuGap.MagneticGrid.pull_row
#print axioms XuGap.MagneticGrid.pull_col
