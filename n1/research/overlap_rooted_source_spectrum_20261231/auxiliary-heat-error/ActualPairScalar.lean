import ActualPairCeiling
import ActualHeatPairCoefficient432
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Identify the extracted scalar with the original linked occupied
projector and exact Tr(H Pi) in the complete paired eigenframe. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Step18Aux.Heat
open Matrix Complex
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators InnerProductSpace
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 (Op Slot)
open ActualHeatPairCoefficient432
variable {N : ℕ+} {U : Paper.GaugeField (N*2)}
variable (h:Paper.Regular (Paper.fermionLinks U))

def pairedSlotEquiv : ActualPair h×Fin 2 ≃ Slot N.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,actualPairBasis_card h])

def spectralBasis : OrthonormalBasis (Slot N.val) ℂ (Euc N) :=
  (actualPairBasis h).reindex (pairedSlotEquiv h)

def spectralLam (i:Slot N.val) : ℝ := actualLam h ((pairedSlotEquiv h).symm i).1

def frameU : Matrix.unitaryGroup (Slot N.val) ℂ :=
  ⟨(EuclideanSpace.basisFun (Slot N.val) ℂ).toBasis.toMatrix (spectralBasis h).toBasis,
    (EuclideanSpace.basisFun (Slot N.val) ℂ).toMatrix_orthonormalBasis_mem_unitary (spectralBasis h)⟩

theorem frameU_apply (i j:Slot N.val) :
    (frameU h).val i j=pairVec h ((pairedSlotEquiv h).symm j) i := by
  change (spectralBasis h) j i=_
  rw [spectralBasis,OrthonormalBasis.reindex_apply,actualPairBasis_apply]

theorem frameH_mul (i:Slot N.val) :
    Hlinked N U *ᵥ (fun j=>(frameU h).val j i) =
      (spectralLam h i:ℂ) • (fun j=>(frameU h).val j i) := by
  simp only [frameU_apply]
  have hh := Module.End.mem_eigenspace_iff.mp (pairVec_eig h ((pairedSlotEquiv h).symm i))
  funext j
  exact congrArg (fun x:Euc N=>x j) hh

theorem linked_h_spectral : Hlinked N U=YM.CF.spectral (frameU h) (spectralLam h) := by
  let V:Op N.val := (frameU h).val
  have he : Hlinked N U*V=V*diagonal (fun i=>(spectralLam h i:ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hh:=congrFun (frameH_mul h j) i
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm,V] using hh
  have hv : V*star V=1 := (frameU h).property.2
  unfold YM.CF.spectral
  rw [YM.CF.twist_formula]
  change Hlinked N U=V*diagonal _*star V
  rw [←he,mul_assoc,hv,mul_one]

include h in
theorem actual_native_safe : YM.CF.Safe (Hlinked N U) := by
  refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mp (linked_h_hermitian N U h),?_,?_⟩
  · rw [linked_h_spectral h,YM.CF.spectral,YM.CF.twist_norm,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have hh := actual_lam_ceiling h ((pairedSlotEquiv h).symm i).1
    simpa [spectralLam,Complex.norm_real,Real.norm_eq_abs] using hh.trans (by norm_num : (13:ℝ)≤16)
  · apply Matrix.le_iff.mpr
    rw [show (1/2:ℝ) • (1:Op N.val)=(1/2:ℂ)•1 by
      rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]; rfl]
    exact linked_h_margin N U h

theorem actual_polarity_eq (A:Op N.val) :
    XuGap.ActualFiniteSU2OverlapU01.polarity A=YM.CF.polarity A := by
  unfold XuGap.ActualFiniteSU2OverlapU01.polarity YM.CF.polarity YM.CF.rsEval
    YM.CF.rsTerm XuGap.ActualFiniteSU2OverlapU01.slack YM.CF.slack
  have hcast (r:ℝ) (B:Op N.val) : (r:ℂ)•B=r•B := rfl
  simp only [show (1/16:ℂ)=((1/16:ℝ):ℂ) by norm_num,
    show (1/256:ℂ)=((1/256:ℝ):ℂ) by norm_num,hcast,coeff_equal]

theorem occupied_eq_projector :
    occupiedLinked N U=YM.CF.projector (Hlinked N U) := by
  unfold occupiedLinked Hlinked YM.CF.projector
  rw [actual_polarity_eq]
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num]
  rfl

theorem occupied_spectral :
    occupiedLinked N U=YM.CF.spectral (frameU h) (YM.CF.occ (spectralLam h)) := by
  have hs : YM.CF.Safe (YM.CF.spectral (frameU h) (spectralLam h)) := by
    rw [←linked_h_spectral]
    exact actual_native_safe h
  rw [occupied_eq_projector,linked_h_spectral h,YM.CF.projector_spectral _ _ hs]

/-- Source scalar is exactly the real positive-band trace of H Pi; the
real exponent is the full paired energy, with the eigenvalue twice. -/
theorem actual_trace_occupied :
    trace (Hlinked N U*occupiedLinked N U)=(plusEnergy (actualLam h):ℂ) := by
  rw [linked_h_spectral h,occupied_spectral h,YM.CF.spectral_mul]
  unfold YM.CF.spectral
  rw [YM.CF.twist_formula,Matrix.trace_mul_comm (A:=((frameU h).val*diagonal _)),
    ←mul_assoc,(frameU h).property.1,one_mul,trace_diagonal]
  unfold plusEnergy
  have he : ∀ i:Slot N.val, ((spectralLam h*YM.CF.occ (spectralLam h)) i:ℂ)=
      if 0<spectralLam h i then (spectralLam h i:ℂ) else 0 := by
    intro i
    simp [YM.CF.occ,Pi.mul_apply]
    split_ifs <;> simp
  simp_rw [he]
  let f (j:ActualPair h×Fin 2) : ℂ := if 0<actualLam h j.1 then (actualLam h j.1:ℂ) else 0
  let g (i:Slot N.val) : ℂ := if 0<spectralLam h i then (spectralLam h i:ℂ) else 0
  have hh := Fintype.sum_equiv (pairedSlotEquiv h) f g (by intro i; simp [f,g,spectralLam])
  change ∑ i,g i=_
  rw [←hh,Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  simp only [f]
  split_ifs <;> push_cast <;> ring

#print axioms linked_h_spectral
#print axioms actual_native_safe
#print axioms occupied_spectral
#print axioms actual_trace_occupied
end Step18Aux.Heat
