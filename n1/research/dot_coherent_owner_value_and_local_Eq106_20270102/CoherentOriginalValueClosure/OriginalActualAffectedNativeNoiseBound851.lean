import OriginalActualAffectedOwnedPathPrice851
import OriginalActualVeryLargeSeedPrice851
import OriginalActualAffectedNativeFineBound851

/-! Actual noise contribution to original (10.14). The source is the
literal V_b Q_b(U)^-1 compact curvature, not a weak fine plaquette.
Strong threshold is the true 2W0t and physical owner closure; every
true noise source column once, bounded inputs per affected target. -/
namespace XuGap.ActualAffectedNativeNoiseBound851
open ActualPhysicalRowPriceBinding851 ActualPhysicalRowsBuild851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualAffectedOwnedPathPrice851 ActualAffectedNativeFineBound851 ActualVeryLargeSeedPrice851
open scoped BigOperators Matrix
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C][DecidableEq B]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def noiseCoef (z i:BC B):ℝ:=if z=i then Real.sqrt X.κ else 0

omit [Fintype B] [Fintype K] [DecidableEq F] [DecidableEq C] [DecidableEq B] in
theorem actualNoiseValue (i:BC B):X.eval.noise i=Real.sqrt X.κ*curvature (X.noiseGroup i.1) i.2:=by
  simp [Input.eval,physicalRows,Input.noiseGroup]

omit [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualNoiseSource (i:BC B):
    |X.eval.noise i|≤∑ z:BC B,|noiseCoef X z i| * chord (X.noiseGroup z.1):=by
  classical
  rw [actualNoiseValue X i,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  unfold noiseCoef
  simp only [apply_ite abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact mul_le_mul_of_nonneg_left (curvatureAbs (X.noiseGroup i.1) i.2) (Real.sqrt_nonneg _)

omit [Fintype K] [DecidableEq F] [DecidableEq C] in
theorem actualAffectedMnPrice (Ab:Finset B)(Aff:Finset C)(W Brow Bnoise:ℝ)
    (hW:0≤W)(ht:0≤X.t)(hBr:0≤Brow)(hB:0≤Bnoise)
    (hMrow:∀ q∈affectedSlots Aff,∑ i:BC B,|X.M (.inr i) q|≤Brow)
    (hMcol:∀ i:BC B,∑ q:CC C,|X.M (.inr i) q|≤Bnoise)
    (hPath:∀ q∈affectedSlots Aff,∀ i:BC B,i.1∉Ab→2*W*X.t<chord (X.noiseGroup i.1) → X.M (.inr i) q=0):
    (∑ q∈affectedSlots Aff,∑ i:BC B,|X.M (.inr i) q| * |X.eval.noise i|)≤
      (2*W*X.t)*(Brow*Real.sqrt X.κ)*(6*(Aff.card:ℝ))+
      (Bnoise*Real.sqrt X.κ)*(3*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b))):=by
  classical
  let R:=affectedSlots Aff
  let O:Finset (BC B):=Ab.product Finset.univ
  have hMlocal:∀ i:BC B,∑ q∈R,|X.M (.inr i) q|≤Bnoise:=by
    intro i
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)).trans (hMcol i)
  have hPath':∀ q∈R,∀ z:BC B,z∉O → 2*W*X.t<chord (X.noiseGroup z.1) →
      ∀ i:BC B,X.M (.inr i) q=0 ∨ noiseCoef X z i=0:=by
    intro q hq z hz hstrong i
    by_cases hi:z=i
    · left
      subst i
      exact hPath q hq z (by simpa [O] using hz) hstrong
    · right
      simp [noiseCoef,hi]
  have hRow(i:BC B):∑ z:BC B,|noiseCoef X z i|≤Real.sqrt X.κ:=by
    unfold noiseCoef
    simp [apply_ite abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hCol(z:BC B):∑ i:BC B,|noiseCoef X z i|≤Real.sqrt X.κ:=by
    unfold noiseCoef
    simp [apply_ite abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hh:=actualOwnedAffectedPrice (fun i:BC B=>fun q:CC C=>X.M (.inr i) q) (noiseCoef X) R O X.eval.noise
    (fun z:BC B=>chord (X.noiseGroup z.1)) (2*W*X.t) Brow Bnoise (Real.sqrt X.κ) (Real.sqrt X.κ)
    (by positivity) hBr hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun _=>Real.sqrt_nonneg _)
    (actualNoiseSource X) hMrow hMlocal hRow (fun z _ _=>hCol z) hPath'
  have hcard:(R.card:ℝ)=6*(Aff.card:ℝ):=by simp [R,affectedSlots,Finset.card_product,Fintype.card_prod,mul_comm]
  have hset:O.filter (fun z=>2*W*X.t<chord (X.noiseGroup z.1))=(veryNoise X Ab (2*W*X.t)).product (Finset.univ:Finset (Fin 3)):=by
    ext z
    simp [O,veryNoise,and_comm]
  have hsum:(∑ z∈(veryNoise X Ab (2*W*X.t)).product (Finset.univ:Finset (Fin 3)),chord (X.noiseGroup z.1))=
      3*(∑ b∈veryNoise X Ab (2*W*X.t),chord (X.noiseGroup b)):=by
    calc
      _=∑ b∈veryNoise X Ab (2*W*X.t),∑ _c:Fin 3,chord (X.noiseGroup b):=Finset.sum_product' _ _ _
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
  rw [hcard,hset,hsum] at hh
  exact hh

end
end XuGap.ActualAffectedNativeNoiseBound851
#print axioms XuGap.ActualAffectedNativeNoiseBound851.actualNoiseValue
#print axioms XuGap.ActualAffectedNativeNoiseBound851.actualNoiseSource
#print axioms XuGap.ActualAffectedNativeNoiseBound851.actualAffectedMnPrice
