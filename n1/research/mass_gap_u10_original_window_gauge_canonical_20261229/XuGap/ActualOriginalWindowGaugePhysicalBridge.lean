import XuGap.ActualOriginalWindowGaugeOriginalAction
namespace XuGap
noncomputable section
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {a m n r p:Type} [Fintype a] [Fintype m] [Fintype n] [Fintype r]
 [DecidableEq a] [DecidableEq n]
/-- The two original Window (2)(4) read prescriptions integrate the
same physical normalized Gaussian, with actual root-coordinate
map u=Vv+Gf and original fine/coarse data. Relabeling dimensions and
injectivity are precisely the cut coordinate chart's named premises. -/
theorem actualWindowGaugePhysicalBridge
    (e:(a⊕n)≃m⊕(n⊕r))
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (dc:Matrix n r ℝ)
    (hVG:Function.Injective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2))
    (d1:Matrix p a ℝ) (α:ℝ) (i j:p):
    let A:=Kf+α • (Qr.transpose*Qr)
    let X:=α • Qr.transpose
    let D:=α • (1:Matrix n n ℝ)+dc*dc.transpose
    let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
    let L:=actualWindowFineCurl (n:=n) d1
    let u:=fun x:m⊕(n⊕r)→ℝ=>V.mulVec (x∘Sum.inl)+G.mulVec (x∘Sum.inr∘Sum.inr)
    let B:=fun x:m⊕(n⊕r)→ℝ=>x∘Sum.inr∘Sum.inl
    let q:=fun x=>originalRealQuadratic944 Kf (u x)+
      α*((B x-Qr.mulVec (u x)) ⬝ᵥ (B x-Qr.mulVec (u x)))+
      (dc.transpose.mulVec (B x) ⬝ᵥ dc.transpose.mulVec (B x))
    (∫ z:(a⊕n)→ℝ,(L.mulVec z i)*(L.mulVec z j)*Real.exp (-originalRealQuadratic944 Q z/2))/
      (∫ z:(a⊕n)→ℝ,Real.exp (-originalRealQuadratic944 Q z/2))=
    (∫ x:m⊕(n⊕r)→ℝ,(d1.mulVec (u x) i)*(d1.mulVec (u x) j)*Real.exp (-q x/2))/
      (∫ x:m⊕(n⊕r)→ℝ,Real.exp (-q x/2)):=by
  let A:=Kf+α • (Qr.transpose*Qr)
  let X:=α • Qr.transpose
  let D:=α • (1:Matrix n n ℝ)+dc*dc.transpose
  let Q:=Matrix.fromBlocks A (-X) (-X.transpose) D
  let L:=actualWindowFineCurl (n:=n) d1
  let u:=fun x:m⊕(n⊕r)→ℝ=>V.mulVec (x∘Sum.inl)+G.mulVec (x∘Sum.inr∘Sum.inr)
  let B:=fun x:m⊕(n⊕r)→ℝ=>x∘Sum.inr∘Sum.inl
  let q:=fun x=>originalRealQuadratic944 Kf (u x)+
      α*((B x-Qr.mulVec (u x)) ⬝ᵥ (B x-Qr.mulVec (u x)))+
      (dc.transpose.mulVec (B x) ⬝ᵥ dc.transpose.mulVec (B x))
  let M:=actualWindowGaugeCoordinateMap (n:=n) V G
  let f:=fun z:a⊕n→ℝ=>(L.mulVec z i)*(L.mulVec z j)*Real.exp (-originalRealQuadratic944 Q z/2)
  let g:=fun z:a⊕n→ℝ=>Real.exp (-originalRealQuadratic944 Q z/2)
  have hqm:=originalRealQuadraticMeas944 Q
  have hf:StronglyMeasurable f:=(by dsimp [f];fun_prop : Measurable f).stronglyMeasurable
  have hg:StronglyMeasurable g:=(by dsimp [g];fun_prop : Measurable g).stronglyMeasurable
  have hM:=actualWindowGaugeCoordinateMap_injective (n:=n) V G hVG
  have hq(x:m⊕(n⊕r)→ℝ):originalRealQuadratic944 Q (M.mulVec x)=q x:=by
    rw [actualWindowGaugeCoordinateMap_read]
    exact actualWindowGaugeOriginalAction Kf Qr dc α (u x) (B x)
  have hL(x:m⊕(n⊕r)→ℝ):L.mulVec (M.mulVec x)=d1.mulVec (u x):=by
    rw [actualWindowGaugeCoordinateMap_read]
    ext k
    simp [L,actualWindowFineCurl,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_def,u]
  have he(x:m⊕(n⊕r)→ℝ):f (M.mulVec x)=
      (d1.mulVec (u x) i)*(d1.mulVec (u x) j)*Real.exp (-q x/2):=by
    dsimp [f]
    rw [hL,hq]
  have he'(x:m⊕(n⊕r)→ℝ):g (M.mulVec x)=Real.exp (-q x/2):=by
    dsimp [g]
    rw [hq]
  change (∫ z,f z)/(∫ z,g z)=
     (∫ x,(d1.mulVec (u x) i)*(d1.mulVec (u x) j)*Real.exp (-q x/2))/
     (∫ x,Real.exp (-q x/2))
  simp_rw [←he,←he']
  exact (actualWindowCrossChartRatio e M hM f g hf hg).symm
#print axioms actualWindowGaugePhysicalBridge
end
end XuGap
