import Step05ActualNativeGaugeCompletionEnergyReceiver432
import Step05ActualNativeG0UniformEnergy432
import Step05ActualNativeG0Positive432
import Step05ActualNativePfineRtot432

/-! The same original L0 polynomial in T0 contracts by the true
mass floor of G0. Remaining input is the exact local frame derivative
X0 energy price, not an independently assumed L0 inverse. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeT0Contraction432(step:ActualOrdinaryHistoryStep)(v:RawTopOriginalGaugeSite432 N→ℝ):
    rawTopNativeSqEnergy432 (rawTopOriginalT0432 N step*ᵥv)≤rawTopNativeSqEnergy432 v:=by
  let G:=rawTopOriginalG0432 N step
  let T:=rawTopOriginalT0432 N step
  let α:=((step.L:ℝ)⁻¹)^2
  have hG:IsUnit G.det:=(Matrix.isUnit_iff_isUnit_det _).mp (rawTopActualG0Positive432 (N:=N) step).isUnit
  have hGT:G*T=α • 1:=by
    unfold T rawTopOriginalT0432
    rw [Matrix.mul_smul,Matrix.mul_nonsing_inv G hG]
  have he:=rawTopActualG0UniformEnergy432 N step (T*ᵥv)
  rw [Matrix.mulVec_mulVec,hGT,Matrix.smul_mulVec,Matrix.one_mulVec] at he
  unfold rawTopNativeSqEnergy432
  simp_rw [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum] at he
  have hα:((step.L:ℝ)^4)*α^2=1:=by
    have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
    unfold α
    field_simp
  rw [←mul_assoc,hα,one_mul] at he
  exact he

theorem rawTopNativeMatrixPowEnergy432 {I:Type}[Fintype I][DecidableEq I](T:Matrix I I ℝ)
    (hT:∀v,rawTopNativeSqEnergy432 (T*ᵥv)≤rawTopNativeSqEnergy432 v)
    (v:I→ℝ)(k:ℕ):rawTopNativeSqEnergy432 (T^k*ᵥv)≤rawTopNativeSqEnergy432 v:=by
  induction k with
  | zero=>simp [Matrix.one_mulVec]
  | succ k ih=>
    rw [pow_succ',←Matrix.mulVec_mulVec]
    exact (hT _).trans ih

theorem rawTopNativeMatrixFourPolyEnergy432 {I:Type}[Fintype I][DecidableEq I](T:Matrix I I ℝ)
    (hT:∀v,rawTopNativeSqEnergy432 (T*ᵥv)≤rawTopNativeSqEnergy432 v)
    (v:I→ℝ):rawTopNativeSqEnergy432 ((1+T+T^2+T^3)*ᵥv)≤16*rawTopNativeSqEnergy432 v:=by
  rw [show (1+T+T^2+T^3)=(1+T)+(T^2+T^3) by abel]
  simp only [Matrix.add_mulVec,Matrix.one_mulVec]
  have h0:=rawTopNativeSqEnergyAdd432 (v+T*ᵥv) (T^2*ᵥv+T^3*ᵥv)
  have h1:=rawTopNativeSqEnergyAdd432 v (T*ᵥv)
  have h2:=rawTopNativeSqEnergyAdd432 (T^2*ᵥv) (T^3*ᵥv)
  have h3:=hT v
  have h4:=rawTopNativeMatrixPowEnergy432 T hT v 2
  have h5:=rawTopNativeMatrixPowEnergy432 T hT v 3
  linarith only [h0,h1,h2,h3,h4,h5]

theorem rawTopNativeMatrixTransposeEnergy432 {I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
    (R:Matrix I J ℝ)(B:ℝ)(hB:0≤B)
    (hR:∀q,rawTopNativeSqEnergy432 (R*ᵥq)≤B*rawTopNativeSqEnergy432 q)(v:I→ℝ):
    rawTopNativeSqEnergy432 (Rᵀ*ᵥv)≤B*rawTopNativeSqEnergy432 v:=by
  let q:=Rᵀ*ᵥv
  let a:=rawTopNativeSqEnergy432 q
  let b:=rawTopNativeSqEnergy432 v
  have ha:0≤a:=by unfold a rawTopNativeSqEnergy432;positivity
  have hb:0≤b:=by unfold b rawTopNativeSqEnergy432;positivity
  have hdot:v⬝ᵥ(R*ᵥq)=a:=by
    rw [dotProduct_mulVec,←mulVec_transpose]
    change q⬝ᵥq=a
    simp [a,rawTopNativeSqEnergy432,dotProduct,pow_two]
  have hc:(v⬝ᵥ(R*ᵥq))^2≤b*rawTopNativeSqEnergy432 (R*ᵥq):=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (R*ᵥq)
  rw [hdot] at hc
  have he:a^2≤b*(B*a):=hc.trans (mul_le_mul_of_nonneg_left (hR q) hb)
  by_cases h:a=0
  · change a≤B*b
    rw [h]
    positivity
  · change a≤B*b
    have hpos:0<a:=lt_of_le_of_ne ha (fun e=>h e.symm)
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [he]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeT0Contraction432
#print axioms Step17Source.Occupied.Marked.rawTopNativeMatrixFourPolyEnergy432

#print axioms Step17Source.Occupied.Marked.rawTopNativeMatrixTransposeEnergy432
