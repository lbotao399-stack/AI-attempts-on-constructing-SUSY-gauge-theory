
import XuGap.MeasureShell
import XuGap.ActualMovingNull
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (p : EnergyCut (G.P 0) T.cut) {E r : ℝ} (he : 0<E) (hr : 0<r)
variable (hRep : ∀ z, CutRep T E (G.spinP z) (cutSpinSymbol E z)) (Y : H→L[ℂ] H)

include hRep in
theorem actualMovingPatch_ofOddBox (b : TransferBand (r*E) (T.moving Y E r))
    {K : ℝ} (_hK : 0≤K) (z : ℂ)
    (hOdd : ∀ (a : Fin 3→ℝ), (∀ i,0<a i) → ∀ x:Momentum,
      ‖∫ y, boxKernel spatialKernel a 0 y • bandAct (G.scaledRealCut z p he hr) false (T.moving Y E r (x+spaceVector y))‖≤
        K*√(a 0*a 1*a 2))
    {τ : ℝ} (ht : 0<τ)
    {d g : 𝓢(Momentum,ℂ)} (hd : ∀ k,d k≠0→‖k‖≤8)
    (hg : ∀ k,d k*(⟪k,(2:ℝ) • nullChart z⟫_ℝ:ℂ)=g k) :
    ‖shellRead g τ (T.moving Y E r)‖≤2*spinCost z*oddPatchCost d K 8*√(r*E)*√τ := by
  let A := T.moving Y E r
  let Q := G.scaledRealCut z p he hr
  have hreg := T.moving_regular Y he.le r
  have hreg' := hreg.act Q false
  have hvol := boost_volume zero_lt_one (by positivity : 0<8*τ) 0
  rw [Real.one_rpow,Real.one_rpow,one_mul,one_mul,div_one,Real.mul_rpow (by norm_num) ht.le] at hvol
  let U := bandAct Q false
  have o := (restTransfer b.waves b.M b.bounded b.limit).map U
  have ins := o.insert zero_lt_one le_rfl ht (by norm_num : (0:ℝ)<8) hd
  simp only [map_zero,add_zero] at ins
  have hi : ‖shellRead d τ (fun x=>U (A x))‖≤oddPatchCost d K 8*τ^((3:ℝ)/2) := by
    rw [ins]
    refine (shellRead_norm d τ (M:=K*(8^((3:ℝ)/2)*τ^((3:ℝ)/2))) (fun x=> ?_)).trans_eq ?_
    · have h0 := hOdd (boostWidths 1 (8*τ)) (boost_widths_pos zero_lt_one (by positivity)) x
      rw [hvol] at h0
      exact h0
    · unfold oddPatchCost
      ring
  have hm : Q*Q+Q*Q=(2:ℂ) • (Q*Q) := (two_smul ℂ _).symm
  have hc : ‖bandAct Q true (shellRead d τ (fun x=>bandAct Q false (A x)))‖ ≤
      2*(spinCost z*√(r*E))*(oddPatchCost d K 8*τ^((3:ℝ)/2)) :=
    (rotated_norm Q _ true).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (G.realCut_bound z p he hr) (by norm_num))
      hi (norm_nonneg _) (by have := spinCost_nonneg z; positivity))
  have m := hreg.read_mixed hm d τ
  rw [← two_smul ℂ] at m
  have n := (smul_right_inj (by norm_num : (2:ℂ)≠0)).mp m
  rw [← n,shell_derivative_norm hreg (hreg.derivative hm)
    (actualMovingNull T G p he hr z hRep Y) ht hg] at hc
  apply le_of_mul_le_mul_left _ ht
  have hp : τ^((3:ℝ)/2)=τ*√τ := by
    calc
      τ^((3:ℝ)/2)=τ^((1:ℝ)+1/2) := by norm_num
      _=τ^((1:ℝ))*τ^((1:ℝ)/2) := Real.rpow_add ht _ _
      _=τ*√τ := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
  rw [hp] at hc
  nlinarith

#print axioms XuGap.actualMovingPatch_ofOddBox
end XuGap