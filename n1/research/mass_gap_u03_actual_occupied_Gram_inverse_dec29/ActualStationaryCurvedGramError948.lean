import XuGap.ActualStationaryWeightedGramProduct948

/-! Original Curvature §3 literal residual from two distinct sources:
actual curved/free Gram error and ordered two-symbol transport
defect. The original inverse reserve is δ L^68, not a stipulated
norm of a separately fitted residual. -/
noncomputable section
namespace XuGap.ActualStationaryCurvedGramError948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryWeightedGramProduct948
variable {I:Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem bound_add (w:I→I→ℝ) (hw:∀ i j,0≤w i j) (A B:Matrix I I ℂ)
    (C D:ℝ) (hA:bound w A C) (hB:bound w B D):bound w (A+B) (C+D) := by
  have h(i j:I):cost w (A+B) i j≤cost w A i j+cost w B i j:=by
    unfold cost
    rw [Matrix.add_apply,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw _ _)
  constructor
  · intro i
    calc
      _≤∑ j,(cost w A i j+cost w B i j):=Finset.sum_le_sum fun j _=>h i j
      _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add (hA.1 _) (hB.1 _)
  · intro j
    calc
      _≤∑ i,(cost w A i j+cost w B i j):=Finset.sum_le_sum fun i _=>h i j
      _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add (hA.2 _) (hB.2 _)

omit [DecidableEq I] in
theorem bound_neg (w:I→I→ℝ) (A:Matrix I I ℂ) (C:ℝ) (hA:bound w A C):
    bound w (-A) C:=by simpa [bound,cost,Matrix.neg_apply,norm_neg] using hA

omit [DecidableEq I] in
theorem bound_mono (w:I→I→ℝ) (A:Matrix I I ℂ) (C D:ℝ) (hA:bound w A C) (h:C≤D):
    bound w A D:=⟨fun i=>(hA.1 i).trans h,fun j=>(hA.2 j).trans h⟩

theorem curved_error (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (ht:∀ i j k,w i k≤w i j*w j k)
    (Z Z0 Q:Matrix I I ℂ) (A B D:ℝ) (hA:0≤A) (hB:0≤B)
    (hZ:bound w (Z-Z0) A) (hQ:bound w Q B) (hP:bound w (1-Z0*Q) D):
    bound w (1-Z*Q) (D+A*B) := by
  have hM:=matrix_bound_mul w hw ht (Z-Z0) Q A B hA hB hZ hQ
  have h:=bound_add w hw (1-Z0*Q) (-((Z-Z0)*Q)) D (A*B) hP (bound_neg w _ _ hM)
  have hEq:1-Z*Q=(1-Z0*Q)+-((Z-Z0)*Q):=by rw [sub_mul]; abel
  rw [hEq]
  exact h

omit [Fintype I] [DecidableEq I] in
theorem original_power_reserve (L δ CA CB CD:ℝ)
    (hL:1≤L) (hδ:0≤δ) (hCD:0≤CD):
    CD*δ*L^32+(CA*δ*L^54)*(CB*L^14)≤(CD+CA*CB)*δ*L^68 := by
  have hLp:0≤L:=by linarith
  have hpow: L^32≤L^68:=pow_le_pow_right₀ hL (by decide)
  calc
    _≤CD*δ*L^68+(CA*δ*L^54)*(CB*L^14):=add_le_add_right
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCD hδ)) _
    _=_:=by ring

theorem literal_original_error (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (ht:∀ i j k,w i k≤w i j*w j k)
    (Z Z0 Q:Matrix I I ℂ) (L δ CA CB CD:ℝ)
    (hL:1≤L) (hδ:0≤δ) (hCA:0≤CA) (hCB:0≤CB) (hCD:0≤CD)
    (hZ:bound w (Z-Z0) (CA*δ*L^54)) (hQ:bound w Q (CB*L^14))
    (hP:bound w (1-Z0*Q) (CD*δ*L^32)):
    bound w (1-Z*Q) ((CD+CA*CB)*δ*L^68) := by
  have hLp:0≤L:=by linarith
  exact bound_mono w _ _ _ (curved_error w hw ht Z Z0 Q _ _ _ (by positivity) (by positivity) hZ hQ hP)
    (original_power_reserve L δ CA CB CD hL hδ hCD)

end XuGap.ActualStationaryCurvedGramError948
end
#print axioms XuGap.ActualStationaryCurvedGramError948.bound_add
#print axioms XuGap.ActualStationaryCurvedGramError948.bound_neg
#print axioms XuGap.ActualStationaryCurvedGramError948.bound_mono
#print axioms XuGap.ActualStationaryCurvedGramError948.curved_error
#print axioms XuGap.ActualStationaryCurvedGramError948.original_power_reserve
#print axioms XuGap.ActualStationaryCurvedGramError948.literal_original_error
