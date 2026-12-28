import NativeConjugate
import BothTrials
import MatrixBand

/-!
# The spin reflection exchanges the two chiralities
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
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualNativeHalfOverlapComparator

theorem to_landau (v : Spin) : fromSpin v = toLandau (asSite v) := by
  apply toSpin.injective
  rw [spin_cancel]
  exact (congrArg asSite.symm (inverse_right (asSite v))).symm

theorem native_at (v : Fields n) (i : FullIndex n) :
    nativeVector n v i =
      toLandau (asSite (v ((neutralSite n).symm i.1) i.2.1)) i.2.2 := by
  change readFiber (v ((neutralSite n).symm i.1)) i.2.1 i.2.2 = _
  rw [readFiber_at,to_landau]

omit [NeZero n] in
theorem cut_spin (v : Fields n) :
    plusProjection n v = asSite.symm (fun x => asSite.symm
      (fun j => !₂[v x j 0,v x j 1,0,0])) := by
  let a : Fields n := asSite.symm fun x => asSite.symm fun j => !₂[v x j 0,v x j 1,0,0]
  have m : a ∈ physicalPlus n := (physicalPlus_iff a).mpr (fun _ _ => ⟨rfl,rfl⟩)
  refine Submodule.eq_orthogonalProjection_of_mem_orthogonal m ?_
  apply ((physicalPlus n).mem_orthogonal _).mpr
  intro u hu
  rw [physicalPlus_iff] at hu
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro x _
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  change ⟪u x j,v x j - !₂[v x j 0,v x j 1,0,0]⟫_ℂ = 0
  simp [PiLp.inner_apply,Fin.sum_univ_four,(hu x j).1,(hu x j).2]

theorem native_plus (v : Fields n) (i : FullIndex n) :
    nativeVector n (plusProjection n v) i =
      if i.2.2=0 ∨ i.2.2=3 then nativeVector n v i else 0 := by
  rcases i with ⟨x,j,k⟩
  rw [cut_spin,native_at,native_at]
  fin_cases k <;> simp [toLandau,asSite]

theorem native_dirac (M : Op n) (v : Fields n) (i : FullIndex n) :
    nativeVector n (bandDirac M v) i =
      if i.2.2=0 ∨ i.2.2=3 then nativeVector n (onFields M v) i
        else nativeVector n v i - nativeVector n (onFields M v) i := by
  rw [literal_dirac,map_add,Pi.add_apply,native_plus,map_sub,Pi.sub_apply,native_plus,
    map_sub,Pi.sub_apply]
  split <;> simp

def reflectedBand (T : Matrix (FullIndex n) (FullIndex n) ℂ) : Op n :=
  pullMatrix (1 - (1/2:ℂ) • (1+T))

theorem native_half (T : Matrix (FullIndex n) (FullIndex n) ℂ) (v : Fields n) :
    nativeVector n (bandDirac (reflectedBand T) v) = halfOverlapMatrix n T *ᵥ nativeVector n v := by
  funext i
  rw [native_dirac,reflectedBand,pull_action,halfOverlapMatrix,
    sub_mulVec,one_mulVec,smul_mulVec_assoc,add_mulVec,one_mulVec,
    smul_mulVec_assoc,add_mulVec,one_mulVec,←mulVec_mulVec,gammaMatrix]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,gammaSign]
  split <;> ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.to_landau
#print axioms XuGap.MagneticGrid.native_at
#print axioms XuGap.MagneticGrid.cut_spin
#print axioms XuGap.MagneticGrid.native_plus
#print axioms XuGap.MagneticGrid.native_dirac
#print axioms XuGap.MagneticGrid.native_half
