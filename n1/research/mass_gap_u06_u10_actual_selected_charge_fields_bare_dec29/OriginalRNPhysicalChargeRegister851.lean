import XuGap.OriginalRNPhysicalChargeBand851
namespace XuGap
noncomputable section
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (G:Superalgebra S.resolution.smooth) (r:EnergyCut (G.P 0) S.cut)
def originalRNPhysicalChargeCol851 (b:Bool) (i:Fin 2) (k:ℕ):H→L[ℂ]H:=
  if b then originalRNPhysicalBarCol851 S G r i k else originalRNPhysicalQCol851 S G r i k
def originalRNPhysicalChargeAct851 (b:Bool) (i:Fin 2):Module.End ℂ S.resolution.smooth:=
  if b then G.bar i else G.Q i
omit [CompleteSpace H] in
theorem originalRNPhysicalChargeCol_read851 (b:Bool) (i:Fin 2) (k:ℕ) (v:H):
    originalRNPhysicalChargeCol851 S G r b i k v=(originalRNPhysicalChargeAct851 S G b i (originalRNPhysicalBandCore851 S k v):H):=by
  cases b
  · exact originalRNPhysicalQCol_read851 S G r i k v
  · exact originalRNPhysicalBarCol_read851 S G r i k v
include r in
omit [CompleteSpace H] in
theorem originalRNPhysicalChargeAct_band851 (b:Bool) (i:Fin 2) (k:ℕ) (v:S.resolution.smooth):
    S.resolution.band k (originalRNPhysicalChargeAct851 S G b i v:H)=
      (originalRNPhysicalChargeAct851 S G b i (originalRNPhysicalBandCore851 S k v):H):=by
  cases b
  · exact originalRNPhysicalQBandAction851 S G r i k v
  · exact originalRNPhysicalBarBandAction851 S G r i k v
omit [CompleteSpace H] in
theorem originalRNPhysicalChargeCol_bound851 (b:Bool) (i:Fin 2) (k:ℕ):
    ‖originalRNPhysicalChargeCol851 S G r b i k‖≤2*(1+(k:ℝ))^1:=by
  have hs:2*Real.sqrt ((k:ℝ)+1)≤2*(1+(k:ℝ))^1:=by
    have h:Real.sqrt ((k:ℝ)+1)≤(k:ℝ)+1:=Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [show 0≤(k:ℝ) by positivity]⟩
    rw [pow_one]
    linarith
  have h:=G.op_norm r (show 0≤(k:ℝ)+1 by positivity) i
  cases b
  · exact ((norm_mul_le _ _).trans ((mul_le_mul h.1 (S.resolution.contract k) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))).trans hs
  · exact ((norm_mul_le _ _).trans ((mul_le_mul h.2 (S.resolution.contract k) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))).trans hs

omit [CompleteSpace H] in
theorem originalRNPhysicalChargeCol_right851 (b:Bool) (i:Fin 2) (k:ℕ):
    originalRNPhysicalChargeCol851 S G r b i k*S.resolution.band k=originalRNPhysicalChargeCol851 S G r b i k:=by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply,originalRNPhysicalChargeCol_read851,originalRNPhysicalChargeCol_read851]
  have he:originalRNPhysicalBandCore851 S k (S.resolution.band k v)=originalRNPhysicalBandCore851 S k v:=Subtype.ext (by
    change S.resolution.band k (S.resolution.band k v)=S.resolution.band k v
    simpa using S.resolution.diagonal k k v)
  rw [he]

omit [CompleteSpace H] in
theorem originalRNPhysicalChargeCol_diag851 (b:Bool) (i:Fin 2) (j k:ℕ):
    S.resolution.band k*originalRNPhysicalChargeCol851 S G r b i j=
      if j=k then originalRNPhysicalChargeCol851 S G r b i j else 0:=by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply,originalRNPhysicalChargeCol_read851,originalRNPhysicalChargeAct_band851 S G r]
  by_cases h:j=k
  · subst k
    simp only [if_true,originalRNPhysicalChargeCol_read851]
    have he:originalRNPhysicalBandCore851 S j (originalRNPhysicalBandCore851 S j v)=originalRNPhysicalBandCore851 S j v:=Subtype.ext (by
      change S.resolution.band j (S.resolution.band j v)=S.resolution.band j v
      simpa using S.resolution.diagonal j j v)
    rw [he]
  · simp only [if_neg h,ContinuousLinearMap.zero_apply]
    have h0: originalRNPhysicalBandCore851 S k (originalRNPhysicalBandCore851 S j v)=0:=by
      exact Subtype.ext (by
        change S.resolution.band k (S.resolution.band j v)=0
        simpa [Ne.symm h] using S.resolution.diagonal k j v)
    rw [h0,map_zero]
    rfl

def originalRNPhysicalChargeRegister851 (b:Bool)(i:Fin 2):ActualRNDiagonalRegister S.resolution where
  col:=originalRNPhysicalChargeCol851 S G r b i
  m:=1
  K:=2
  nonneg:=by norm_num
  bound:=originalRNPhysicalChargeCol_bound851 S G r b i
  diagonal:=originalRNPhysicalChargeCol_diag851 S G r b i

theorem originalRNPhysicalChargeRegister_act851 (b:Bool)(i:Fin 2):
    (originalRNPhysicalChargeRegister851 S G r b i).act=originalRNPhysicalChargeAct851 S G b i:=by
  apply LinearMap.ext
  intro v
  apply actualRNSmooth_ext_band
  intro k
  rw [ActualRNDiagonalRegister.band,originalRNPhysicalChargeAct_band851 S G r]
  change originalRNPhysicalChargeCol851 S G r b i k (S.resolution.band k v)=_
  rw [originalRNPhysicalChargeCol_read851]
  have he:originalRNPhysicalBandCore851 S k (S.resolution.band k v)=originalRNPhysicalBandCore851 S k v:=Subtype.ext (by
    change S.resolution.band k (S.resolution.band k v)=S.resolution.band k v
    simpa using S.resolution.diagonal k k (v:H))
  rw [he]
#print axioms originalRNPhysicalChargeCol_bound851
#print axioms originalRNPhysicalChargeCol_right851
#print axioms originalRNPhysicalChargeCol_diag851
#print axioms originalRNPhysicalChargeRegister851
#print axioms originalRNPhysicalChargeRegister_act851
end
end XuGap
