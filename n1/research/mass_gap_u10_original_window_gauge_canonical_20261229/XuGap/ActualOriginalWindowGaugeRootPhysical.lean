import XuGap.ActualOriginalWindowGaugeRootAction
namespace XuGap
noncomputable section
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {m n r a p:Type} [Fintype m] [Fintype n] [Fintype r] [Fintype a]
 [DecidableEq m] [DecidableEq n] [DecidableEq r]
/-- Original Window (4) actual normalized physical curl integral in
the original root chart. Fine field u=Vv+Gf, actual fine Hessian Kf,
predictor Qr and coarse gradient dc. Exact gauge nullity kills the
root coordinate in the physical curl and all Hessian cross terms;
the root chart and actual normalized Gaussian moment yield the
transverse covariance. No independent field or Gaussian fit. -/
theorem actualWindowGaugeRootPhysical
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ) (V:Matrix a m ℝ)
    (G:Matrix a r ℝ) (dc:Matrix n r ℝ) (Li:Matrix r r ℝ)
    (hLi:Li*(dc.transpose*dc)=1)
    (hs:Kf.transpose=Kf) (hg:Kf*G=0) (hG:Qr*G=dc)
    (Ki:Matrix m m ℝ) (hK:(V.transpose*Kf*V).PosDef)
    (hKi:(V.transpose*Kf*V)*Ki=1)
    (d1:Matrix p a ℝ) (hd1:d1*G=0)
    (α:ℝ) (hα:0<α) (i j:p):
    let u:=fun x:m⊕(n⊕r)→ℝ=>V.mulVec (x∘Sum.inl)+G.mulVec (x∘Sum.inr∘Sum.inr)
    let B:=fun x:m⊕(n⊕r)→ℝ=>x∘Sum.inr∘Sum.inl
    let q:=fun x=>originalRealQuadratic944 Kf (u x)+
      α*((B x-Qr.mulVec (u x)) ⬝ᵥ (B x-Qr.mulVec (u x)))+
      (dc.transpose.mulVec (B x) ⬝ᵥ dc.transpose.mulVec (B x))
    (∫ x:m⊕(n⊕r)→ℝ,(d1.mulVec (u x) i)*(d1.mulVec (u x) j)*Real.exp (-q x/2))/
      (∫ x:m⊕(n⊕r)→ℝ,Real.exp (-q x/2))=
      ((d1*V)*Ki*(d1*V).transpose) i j:=by
  let u:=fun x:m⊕(n⊕r)→ℝ=> V.mulVec (x∘Sum.inl)+G.mulVec (x∘Sum.inr∘Sum.inr)
  let B:=fun x:m⊕(n⊕r)→ℝ=>x∘Sum.inr∘Sum.inl
  let q:=fun x=>originalRealQuadratic944 Kf (u x)+
      α*((B x-Qr.mulVec (u x)) ⬝ᵥ (B x-Qr.mulVec (u x)))+
      (dc.transpose.mulVec (B x) ⬝ᵥ dc.transpose.mulVec (B x))
  let E:=actualWindowRootTransform (Qr*V) dc
  let K:=V.transpose*Kf*V
  let QD:=Matrix.fromBlocks K (0:Matrix m (n⊕r) ℝ) 0
      (Matrix.fromBlocks (α • (1:Matrix n n ℝ)) (0:Matrix n r ℝ) 0 (1:Matrix r r ℝ))
  let Q:=star E*QD*E
  let L:=actualWindowFineCurl (n:=n⊕r) (d1*V)
  have hq(x:m⊕(n⊕r)→ℝ):q x=originalRealQuadratic944 Q x:=by
    have hx:x=Sum.elim (x∘Sum.inl) (Sum.elim (B x) (x∘Sum.inr∘Sum.inr)):=by
      funext a
      rcases a with a|(a|a)<;>rfl
    have h:=actualWindowGaugeRootAction Kf Qr V G dc hs hg hG α (x∘Sum.inl) (B x) (x∘Sum.inr∘Sum.inr)
    change originalRealQuadratic944 Q (Sum.elim (x∘Sum.inl) (Sum.elim (B x) (x∘Sum.inr∘Sum.inr)))=q x at h
    rw [←hx] at h
    exact h.symm
  have hL(x:m⊕(n⊕r)→ℝ):d1.mulVec (u x)=L.mulVec x:=by
    dsimp [u]
    rw [actualWindowGaugeRootCurl d1 V G hd1]
    ext j
    simp [L,actualWindowFineCurl,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_def]
  change (∫ x,(d1.mulVec (u x) i)*(d1.mulVec (u x) j)*Real.exp (-q x/2))/
      (∫ x,Real.exp (-q x/2))=_
  simp_rw [hq,hL]
  exact actualWindowGaugeRootIntegral (Qr*V) dc Li hLi (d1*V) K Ki hK hKi α hα i j
#print axioms actualWindowGaugeRootPhysical
end
end XuGap
