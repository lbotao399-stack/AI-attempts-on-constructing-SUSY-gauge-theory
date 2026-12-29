import XuGap.ActualOriginalWindowGaugeRootTransform
import XuGap.ActualOriginalWindowGaugeFinal
namespace XuGap
noncomputable section
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {m n r p:Type} [Fintype m] [Fintype n] [Fintype r]
 [DecidableEq m] [DecidableEq n] [DecidableEq r]
omit [DecidableEq r] in
/-- The literal fine transverse curl is unchanged by the second actual
Window (4) root chart. -/
theorem actualWindowRootCurlTransform (Qr:Matrix n m ℝ) (dc:Matrix n r ℝ)
    (d1:Matrix p m ℝ):
    actualWindowFineCurl (n:=n⊕r) d1*actualWindowRootTransform Qr dc=
      actualWindowFineCurl (n:=n⊕r) d1:=by
  ext i j
  rcases j with j|(j|j) <;>
    simp [Matrix.mul_apply,actualWindowFineCurl,actualWindowRootTransform,Matrix.fromBlocks,Fintype.sum_sum_type,Matrix.one_apply]
/-- Actual normalized integral of the physical transverse curl on the
second original chart (v,B,f)→(v,y,z). The common Jacobian cancels,
since the chart is the very one solved by the original coarse cut
Laplacian, and its actual transverse quadratic precision is K.
No independent Fock or covariance state. -/
theorem actualWindowGaugeRootIntegral (Qr:Matrix n m ℝ) (dc:Matrix n r ℝ)
    (Li:Matrix r r ℝ) (hLi:Li*(dc.transpose*dc)=1) (d1:Matrix p m ℝ)
    (K Ki:Matrix m m ℝ) (hK:K.PosDef) (hKi:K*Ki=1)
    (α:ℝ) (hα:0<α) (i j:p):
    let E:=actualWindowRootTransform Qr dc
    let QD:=Matrix.fromBlocks K 0 0 (Matrix.fromBlocks (α • (1:Matrix n n ℝ)) (0:Matrix n r ℝ) 0 (1:Matrix r r ℝ))
    let Q:=star E*QD*E
    let B:=actualWindowFineCurl (n:=n⊕r) d1
    (∫ x:(m⊕(n⊕r))→ℝ,(B.mulVec x i)*(B.mulVec x j)*
      Real.exp (-originalRealQuadratic944 Q x/2))/
      (∫ x:(m⊕(n⊕r))→ℝ,Real.exp (-originalRealQuadratic944 Q x/2))=
      (d1*Ki*d1.transpose) i j:=by
  let E:=actualWindowRootTransform Qr dc
  let D:=Matrix.fromBlocks (α • (1:Matrix n n ℝ)) (0:Matrix n r ℝ) 0 (1:Matrix r r ℝ)
  let Di:=Matrix.fromBlocks (α⁻¹ • (1:Matrix n n ℝ)) (0:Matrix n r ℝ) 0 (1:Matrix r r ℝ)
  let QD:=Matrix.fromBlocks K (0:Matrix m (n⊕r) ℝ) 0 D
  let Q:=star E*QD*E
  let V:=Matrix.fromBlocks Ki (0:Matrix m (n⊕r) ℝ) 0 Di
  let B:=actualWindowFineCurl (n:=n⊕r) d1
  let f:=fun x:(m⊕(n⊕r))→ℝ=>(B.mulVec x i)*(B.mulVec x j)*
      Real.exp (-originalRealQuadratic944 QD x/2)
  let g:=fun x:(m⊕(n⊕r))→ℝ=>Real.exp (-originalRealQuadratic944 QD x/2)
  have hqm:=originalRealQuadraticMeas944 QD
  have hf:StronglyMeasurable f:=(by dsimp [f];fun_prop : Measurable f).stronglyMeasurable
  have hg:StronglyMeasurable g:=(by dsimp [g];fun_prop : Measurable g).stronglyMeasurable
  have hdet:=actualWindowRootTransform_det Qr dc Li hLi
  have hB:B*E=B:=actualWindowRootCurlTransform Qr dc d1
  have he(x:(m⊕(n⊕r))→ℝ):f (E.toLin' x)=
      (B.mulVec x i)*(B.mulVec x j)*Real.exp (-originalRealQuadratic944 Q x/2):=by
    unfold f
    rw [originalRealQuadraticCongr944]
    simp only [Matrix.toLin'_apply,Matrix.mulVec_mulVec,hB]
    rfl
  have he' (x:(m⊕(n⊕r))→ℝ):g (E.toLin' x)=Real.exp (-originalRealQuadratic944 Q x/2):=by
    unfold g
    rw [originalRealQuadraticCongr944]
  change (∫ x,(B.mulVec x i)*(B.mulVec x j)*Real.exp (-originalRealQuadratic944 Q x/2))/
      (∫ x,Real.exp (-originalRealQuadratic944 Q x/2))=_
  simp_rw [←he,←he']
  rw [originalCommonGaussianRatio944 E hdet f g hf hg]
  have hαI:(α • (1:Matrix n n ℝ)).PosDef:=by
    have he:α • (1:Matrix n n ℝ)=Matrix.diagonal (fun _ : n=>α):=by
      ext k l
      by_cases h:k=l <;> simp [Matrix.one_apply,Matrix.diagonal_apply,h]
    rw [he]
    exact Matrix.posDef_diagonal_iff.mpr (fun _ : n=>hα)
  have hD:D.PosDef:=actualWindowGaugeDiagPositive _ _ hαI Matrix.PosDef.one
  have hQD:QD.PosDef:=actualWindowGaugeDiagPositive _ _ hK hD
  have hDi:D*Di=1:=by
    dsimp [D,Di]
    simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,smul_mul_assoc,mul_smul_comm,hα.ne']
  have hV:QD*V=1:=by
    dsimp [QD,V]
    simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,hKi,hDi]
  obtain ⟨M,hM⟩:=originalWhitenMatrix944 QD hQD
  have hMdet:M.det≠0:=by
    intro hz
    have h:=congrArg Matrix.det hM
    simp [Matrix.det_mul,hz] at h
  change (∫ x,(B.mulVec x i)*(B.mulVec x j)*Real.exp (-originalRealQuadratic944 QD x/2))/
      (∫ x,Real.exp (-originalRealQuadratic944 QD x/2))=_
  rw [actualWindowGaussianLinearCovariance QD V M hV hMdet hM]
  dsimp [B,V]
  rw [actualWindowFineCurlBlock]
#print axioms actualWindowRootCurlTransform
#print axioms actualWindowGaugeRootIntegral
end
end XuGap
