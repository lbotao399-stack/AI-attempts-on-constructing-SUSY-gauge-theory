import XuGap.ActualU2AxialGenerator
import XuGap.ActualU2SectorProjection
import XuGap.ActualU2SourceRank
import Mathlib.Analysis.SpecialFunctions.Complex.Log
namespace XuGap.ActualU2AxialPhase
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2AxialGenerator ActualU2SectorProjection ActualU2GWAlgebra ActualU2SourceRank
variable {n:ℕ} [NeZero n]
theorem axial_hermitian (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    (axialGenerator U).IsHermitian := by
  change star (axialGenerator U)=axialGenerator U
  unfold axialGenerator
  rw [star_mul,star_sub,star_one,actual_chir_star,actual_overlap_star β U h,
    sub_mul,one_mul,mul_assoc,actual_chir_sq,mul_one,mul_sub,mul_one]

-- Exact finite spectral functional calculus of the Hermitian axial generator.
def axialPhase (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (α:ℝ) : Op n :=
    let X:=axial_hermitian β U h
    let W:=X.eigenvectorUnitary.val
    W*Matrix.diagonal (fun i=>Complex.exp (Complex.I*(α:ℂ)*(X.eigenvalues i:ℂ)))*star W

theorem axial_phase_det (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (α:ℝ) :
    (axialPhase β U h α).det=Complex.exp (Complex.I*(α:ℂ)*(nativeSector U:ℂ)) := by
  let X:=axial_hermitian β U h
  let W:=X.eigenvectorUnitary
  have hW : W.val*star W.val=1 := W.property.2
  have hdet : W.val.det*(star W.val).det=1 := by rw [←Matrix.det_mul,hW,Matrix.det_one]
  have hX : axialGenerator U=W.val*Matrix.diagonal (fun i=>(X.eigenvalues i:ℂ))*star W.val := X.spectral_theorem
  have htr : (∑ i:Slot n,(X.eigenvalues i:ℂ)) = (nativeSector U:ℂ) := by
    have ht:=actual_axial_index_integer β U h
    change Matrix.trace (axialGenerator U)=_ at ht
    rw [hX,Matrix.trace_mul_comm,←mul_assoc,W.property.1,one_mul,Matrix.trace_diagonal] at ht
    exact ht
  change (W.val*Matrix.diagonal _*star W.val).det=_
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,hdet,one_mul,Matrix.det_diagonal,←Complex.exp_sum,←Finset.mul_sum,htr]
theorem axial_phase_preserves_action (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (α:ℝ) :
    (axialPhase β U h α)ᵀ*(charge*overlap U)*axialPhase β U h α=charge*overlap U := by
  let X:=axial_hermitian β U h
  let W:=X.eigenvectorUnitary
  let E:Op n:=Matrix.diagonal (fun i=>Complex.exp (Complex.I*(α:ℂ)*(X.eigenvalues i:ℂ)))
  let Λ:Op n:=Matrix.diagonal (fun i=>(X.eigenvalues i:ℂ))
  let B:Op n:=W.valᵀ*(charge*overlap U)*W.val
  have h1 : star W.val*W.val=1 := W.property.1
  have h2 : W.val*star W.val=1 := W.property.2
  have ht1 : W.valᵀ*(star W.val)ᵀ=1 := by rw [←Matrix.transpose_mul,h1,Matrix.transpose_one]
  have ht2 : (star W.val)ᵀ*W.valᵀ=1 := by rw [←Matrix.transpose_mul,h2,Matrix.transpose_one]
  have hX : axialGenerator U=W.val*Λ*star W.val := X.spectral_theorem
  have hx : Λ*B+B*Λ=0 := by
    have h0:=actual_massless_axial_invariance β U h
    rw [hX,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose] at h0
    have hh:=congrArg (fun A:Op n=>W.valᵀ*A*W.val) h0
    simp only [mul_add,add_mul,mul_zero,zero_mul] at hh
    simp only [B,Λ,mul_assoc,←mul_assoc W.valᵀ (star W.val)ᵀ,ht1,one_mul,
      ←mul_assoc (star W.val) W.val,h1,mul_one] at hh ⊢
    exact hh
  have hE : E*B*E=B := by
    ext i j
    have hh:=congrFun (congrFun hx i) j
    simp only [Matrix.add_apply,Matrix.zero_apply,Λ,Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
    have hsum : ((X.eigenvalues i:ℂ)+(X.eigenvalues j:ℂ))*B i j=0 := by
      rw [add_mul,mul_comm (X.eigenvalues j:ℂ)]
      exact hh
    simp only [E,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rcases mul_eq_zero.mp hsum with hzero|hbij
    · rw [mul_right_comm,←Complex.exp_add]
      rw [←mul_add, hzero,mul_zero,Complex.exp_zero,one_mul]
    · simp [hbij]
  change (W.val*E*star W.val)ᵀ*(charge*overlap U)*(W.val*E*star W.val)=_
  rw [Matrix.transpose_mul,Matrix.transpose_mul,show Eᵀ=E by simp [E,Matrix.diagonal_transpose]]
  calc
    _ = (star W.val)ᵀ*(E*B*E)*star W.val := by unfold B; noncomm_ring
    _ = (star W.val)ᵀ*B*star W.val := by rw [hE]
    _ = _ := by unfold B; rw [←mul_assoc (star W.val)ᵀ,←mul_assoc (star W.val)ᵀ,ht2,one_mul,mul_assoc,h2,mul_one]

theorem axial_all_source_law (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (α:ℝ) (k:ℕ)
    (f:Fin k→Fin (slotCount n)→ℂ) :
    orderedWord (slotCount n) k (orderedMatrix (charge*overlap U))
      (fun j=>f j ᵥ* orderedMatrix (axialPhase β U h α)) =
      Complex.exp (Complex.I*(α:ℂ)*(nativeSector U:ℂ)) *
        orderedWord (slotCount n) k (orderedMatrix (charge*overlap U)) f := by
  have hs:=axial_phase_preserves_action β U h α
  have hd:=axial_phase_det β U h α
  have hc: (orderedMatrix (axialPhase β U h α))ᵀ*orderedMatrix (charge*overlap U)*orderedMatrix (axialPhase β U h α)=orderedMatrix (charge*overlap U) := by
    -- All three matrices use the same actual ordered slot equivalence.
    simpa only [ActualU2VacuumSign.ordered_mul,ActualU2VacuumSign.ordered_transpose] using congrArg orderedMatrix hs
  have hdet : (orderedMatrix (axialPhase β U h α)).det=Complex.exp (Complex.I*(α:ℂ)*(nativeSector U:ℂ)) := by
    change (Matrix.reindex (slotOrder n) (slotOrder n) (axialPhase β U h α)).det=_
    rw [Matrix.det_reindex_self,hd]
  conv_lhs => rw [←hc,orderedWord_all_rank_congr,hdet]
#print axioms axial_hermitian
#print axioms axial_phase_det
#print axioms axial_phase_preserves_action
#print axioms axial_all_source_law
end
end XuGap.ActualU2AxialPhase
