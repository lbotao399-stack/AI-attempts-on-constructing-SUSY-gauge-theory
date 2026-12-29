import XuGap.OriginalU11RawFluxCore851
import XuGap.OriginalU11EnergyGraphReverse851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators InnerProductSpace
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)
 (L:V→ₗ[ℂ]S.resolution.smooth) (P:Fin 4→Module.End ℂ V)
 (Q B:Fin 2→Module.End ℂ V)
 
omit [CompleteSpace H] in
theorem originalU11RawNormDiagonal851
    (hAdj:∀ i u v,⟪(L (Q i u):H),(L v:H)⟫_ℂ=⟪(L u:H),(L (B i v):H)⟫_ℂ)
    (hMix:∀ i j w,L (Q i (B j w)+B j (Q i w))=(2:ℂ)•L (originalRawWordBispinor851 P i j w))
    (w:V):
    (‖(L (Q 0 w):H)‖^2+‖(L (B 0 w):H)‖^2)+
    (‖(L (Q 1 w):H)‖^2+‖(L (B 1 w):H)‖^2) =
      4*(⟪(L w:H),(L (P 0 w):H)⟫_ℂ).re := by
  have hpair (i:Fin 2) :
      ‖(L (Q i w):H)‖^2+‖(L (B i w):H)‖^2 =
      2*(⟪(L w:H),(L (originalRawWordBispinor851 P i i w):H)⟫_ℂ).re := by
    have hq : (⟪(L w:H),(L (B i (Q i w)):H)⟫_ℂ).re = ‖(L (Q i w):H)‖^2 := by
      rw [←hAdj i w (Q i w)]
      exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    have hb : (⟪(L w:H),(L (Q i (B i w)):H)⟫_ℂ).re = ‖(L (B i w):H)‖^2 := by
      rw [←inner_conj_symm,hAdj i (B i w) w]
      simp only [Complex.conj_re]
      exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    have he:=congrArg (fun y:S.resolution.smooth=>(⟪(L w:H),(y:H)⟫_ℂ).re) (hMix i i w)
    simp only [map_add,Submodule.coe_add,inner_add_right,Complex.add_re,hb,hq,
      Submodule.coe_smul,inner_smul_right,Complex.mul_re] at he
    norm_num at he
    linarith
  have h0:=hpair 0
  have h1:=hpair 1
  simp [originalRawWordBispinor851,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub,
    Submodule.coe_add,Submodule.coe_sub,inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re] at h0 h1
  linarith

theorem originalU11RawGraphPowerRead851
    (hH:∀ w,L (P 0 w)=actualEnergyGenerator S (L w)) (w:V) (m:ℕ):
    L (((1+P 0)^m) w) = ((originalU11OnePlusEnergy851 S)^m) (L w) := by
  induction m generalizing w with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ,Module.End.mul_apply,pow_succ,Module.End.mul_apply,ih]
    congr 1
    simp [originalU11OnePlusEnergy851,LinearMap.add_apply,Module.End.one_apply,map_add,hH]

theorem originalU11RawEnergyReadComm851 (A:Module.End ℂ V)
    (hH:∀ w,L (P 0 w)=actualEnergyGenerator S (L w))
    (hComm:∀ w,L (P 0 (A w))=L (A (P 0 w)))
    (w:V) (m:ℕ):
    ((originalU11OnePlusEnergy851 S)^m) (L (A w)) =
      L (A (((1+P 0)^m) w)) := by
  induction m generalizing w with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ',Module.End.mul_apply]
    simp [originalU11OnePlusEnergy851,LinearMap.add_apply,Module.End.one_apply,map_add,←hH,hComm]

theorem originalU11RawEnergyNorm851 (x:S.resolution.smooth):
    ‖(actualEnergyGenerator S x:H)‖≤6*S.resolution.pieces.p 3 x := by
  have hN:=originalU11GraphFromSeminorm851 S x 1
  norm_num only [pow_one, Nat.reduceAdd, pow_succ, pow_zero, one_mul] at hN
  have hX:=S.resolution.norm_bound x
  have hMono:=S.resolution.pieces.mono (show 2≤3 by decide) x
  have he : (actualEnergyGenerator S x:H)=
      (originalU11OnePlusEnergy851 S x:H)-(x:H) := by
    simp [originalU11OnePlusEnergy851,LinearMap.add_apply,Module.End.one_apply]
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

theorem originalU11RawChargeNorm851
    (hAdj:∀ i u v,⟪(L (Q i u):H),(L v:H)⟫_ℂ=⟪(L u:H),(L (B i v):H)⟫_ℂ)
    (hMix:∀ i j w,L (Q i (B j w)+B j (Q i w))=(2:ℂ)•L (originalRawWordBispinor851 P i j w))
    (hH:∀ w,L (P 0 w)=actualEnergyGenerator S (L w)) (w:V) (i:Fin 2):
    ‖(L (Q i w):H)‖≤8*S.resolution.pieces.p 3 (L w) ∧
    ‖(L (B i w):H)‖≤8*S.resolution.pieces.p 3 (L w) := by
  have hdiag:=originalU11RawNormDiagonal851 S L P Q B hAdj hMix w
  rw [hH] at hdiag
  have hX:‖(L w:H)‖≤2*S.resolution.pieces.p 3 (L w):=
    (S.resolution.norm_bound (L w)).trans (mul_le_mul_of_nonneg_left
      (S.resolution.pieces.mono (show 2≤3 by decide) (L w)) (by norm_num))
  have hE:=originalU11RawEnergyNorm851 S (L w)
  have hp:0≤S.resolution.pieces.p 3 (L w):=apply_nonneg _ _
  have hI := (re_inner_le_norm (𝕜:=ℂ) (L w:H) (actualEnergyGenerator S (L w):H)).trans
    (mul_le_mul hX hE (norm_nonneg _) (by positivity))
  change (⟪(L w:H),(actualEnergyGenerator S (L w):H)⟫_ℂ).re ≤ _ at hI
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl|rfl <;> constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
      nlinarith [sq_nonneg ‖(L (Q 0 w):H)‖,sq_nonneg ‖(L (Q 1 w):H)‖,
        sq_nonneg ‖(L (B 0 w):H)‖,sq_nonneg ‖(L (B 1 w):H)‖,
        sq_nonneg (S.resolution.pieces.p 3 (L w))]

theorem originalU11RawRegularFromNorm851 (A:Module.End ℂ V)
    (hH:∀ w,L (P 0 w)=actualEnergyGenerator S (L w))
    (hComm:∀ w,L (P 0 (A w))=L (A (P 0 w)))
    (hNorm:∀ w,‖(L (A w):H)‖≤8*S.resolution.pieces.p 3 (L w)):
    OriginalRawWordRegular851 S L A := by
  intro m
  refine ⟨3+m,8*2^m,by positivity,fun w=>?_⟩
  calc
    _≤‖(((originalU11OnePlusEnergy851 S)^m) (L (A w)):H)‖:=
      originalU11SeminormFromEnergy851 S (L (A w)) m
    _=‖(L (A (((1+P 0)^m) w)):H)‖:=by rw [originalU11RawEnergyReadComm851 S L P A hH hComm]
    _≤8*S.resolution.pieces.p 3 (L (((1+P 0)^m) w)):=hNorm _
    _≤8*(2^m*S.resolution.pieces.p (3+m) (L w)):=by
      rw [originalU11RawGraphPowerRead851 S L P hH]
      exact mul_le_mul_of_nonneg_left (originalU11EnergyGraphPowers851 S (L w) 3 m) (by norm_num)
    _=_:=by ring

theorem originalU11RawChargesRegular851
    (hAdj:∀ i u v,⟪(L (Q i u):H),(L v:H)⟫_ℂ=⟪(L u:H),(L (B i v):H)⟫_ℂ)
    (hMix:∀ i j w,L (Q i (B j w)+B j (Q i w))=(2:ℂ)•L (originalRawWordBispinor851 P i j w))
    (hH:∀ w,L (P 0 w)=actualEnergyGenerator S (L w))
    (hQ:∀ i w,L (P 0 (Q i w))=L (Q i (P 0 w)))
    (hB:∀ i w,L (P 0 (B i w))=L (B i (P 0 w))) (i:Fin 2):
    OriginalRawWordRegular851 S L (Q i) ∧ OriginalRawWordRegular851 S L (B i) := by
  exact ⟨originalU11RawRegularFromNorm851 S L P (Q i) hH (hQ i)
      (fun w=>(originalU11RawChargeNorm851 S L P Q B hAdj hMix hH w i).1),
    originalU11RawRegularFromNorm851 S L P (B i) hH (hB i)
      (fun w=>(originalU11RawChargeNorm851 S L P Q B hAdj hMix hH w i).2)⟩

#print axioms originalU11RawEnergyNorm851
#print axioms originalU11RawChargeNorm851
#print axioms originalU11RawRegularFromNorm851
#print axioms originalU11RawChargesRegular851
#print axioms originalU11RawNormDiagonal851
#print axioms originalU11RawGraphPowerRead851
#print axioms originalU11RawEnergyReadComm851
end
end XuGap.NativeSchwartz
