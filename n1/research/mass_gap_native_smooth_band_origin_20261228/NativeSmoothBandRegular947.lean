import XuGap.NativeSmoothBandDirichlet947
namespace XuGap.NativeSmoothBandRegular947
noncomputable section
open scoped BigOperators
open Real Finset XuGap.NativeSmoothBandDirichlet947 XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947 XuGap.NativeSmoothBandRealDenom947 XuGap.NativeOverlapGradientSymbol947

theorem wilsonW_contDiff (n:ℕ∞) : ContDiff ℝ n wilsonW := by
  unfold wilsonW wilsonT wilsonZ
  exact (ContDiff.sum (fun (i:Fin 4) _=>contDiff_const.sub (Real.contDiff_cos.comp ((ContinuousLinearMap.proj i : Momentum→L[ℝ]ℝ).contDiff)))).sub contDiff_const

theorem wilsonS2_contDiff (n:ℕ∞) : ContDiff ℝ n wilsonS2 := by
  unfold wilsonS2
  exact ContDiff.sum (fun (i:Fin 4) _=>(Real.contDiff_sin.comp ((ContinuousLinearMap.proj i : Momentum→L[ℝ]ℝ).contDiff)).pow 2)

theorem wilsonOmega_contDiff (n:ℕ∞) : ContDiff ℝ n wilsonOmega := by
  unfold wilsonOmega
  apply ((wilsonW_contDiff n).pow 2 |>.add (wilsonS2_contDiff n)).sqrt
  intro p
  have h:=wilsonOmega_ge_one p
  intro hz
  simp [wilsonOmega,hz] at h
  linarith

theorem wilsonW_even (p:Momentum):wilsonW (-p)=wilsonW p:=by
  simp [wilsonW,wilsonT,wilsonZ]

theorem wilsonOmega_even (p:Momentum):wilsonOmega (-p)=wilsonOmega p:=by
  simp [wilsonOmega,wilsonW_even,wilsonS2]

theorem even_fderiv_zero (f:Momentum→ℝ) (hf:DifferentiableAt ℝ f 0)
    (he:∀ p,f (-p)=f p) : HasFDerivAt f (0:Momentum→L[ℝ]ℝ) 0 := by
  have hn : HasFDerivAt (fun p:Momentum=>-p) (-(ContinuousLinearMap.id ℝ Momentum)) (0:Momentum):=(hasFDerivAt_id (0:Momentum)).neg
  have hc : HasFDerivAt f (fderiv ℝ f 0) ((fun p:Momentum=>-p) 0):=by simpa using hf.hasFDerivAt
  have h := hc.comp (0:Momentum) hn
  have hfun : f ∘ (fun p:Momentum=>-p)=f:=funext he
  change HasFDerivAt (f ∘ fun p:Momentum=>-p) ((fderiv ℝ f 0).comp (-(ContinuousLinearMap.id ℝ Momentum))) 0 at h
  rw [hfun] at h
  have hEq:=h.unique hf.hasFDerivAt
  have hzero : fderiv ℝ f 0=0:=by
    ext p
    have hh:=congrArg (fun A:Momentum→L[ℝ]ℝ=>A p) hEq
    simp at hh
    change (fderiv ℝ f 0) p=0
    linarith
  simpa only [hzero] using hf.hasFDerivAt

theorem wilsonDenom_zero : HasFDerivAt (fun p:Momentum=>wilsonOmega p+wilsonW p) (0:Momentum→L[ℝ]ℝ) 0:=by
  have h1:=even_fderiv_zero wilsonOmega ((wilsonOmega_contDiff 1).differentiable (by norm_num) 0) wilsonOmega_even
  have h2:=even_fderiv_zero wilsonW ((wilsonW_contDiff 1).differentiable (by norm_num) 0) wilsonW_even
  simpa using h1.add h2

theorem aliasArg_component_contDiff (M:ℕ) (r:Alias) (i:Fin 4) (n:ℕ∞) :
    ContDiff ℝ n (fun p:Momentum=>aliasArg M p r i) := by
  unfold aliasArg
  exact ((ContinuousLinearMap.proj i : Momentum→L[ℝ]ℝ).contDiff.add contDiff_const).div_const _

theorem aliasArg_contDiff (M:ℕ) (r:Alias) (n:ℕ∞) : ContDiff ℝ n (fun p:Momentum=>aliasArg M p r) :=by
  rw [contDiff_pi]
  exact fun i=>aliasArg_component_contDiff M r i n

def analyticBoxProduct (k:ℕ) (q:Momentum):ℝ:=∏ i:Fin 4,dirichletBox k (q i)

theorem analyticBoxProduct_eq (k:ℕ) (q:Momentum) (hq:∀ i,|q i|≤Real.pi):
    analyticBoxProduct k q=boxProduct (2*k+1) q:=by
  unfold analyticBoxProduct boxProduct
  exact Finset.prod_congr rfl (fun i _=>dirichletBox_eq k _ (hq i))

theorem analyticBoxProduct_contDiff (k:ℕ) (n:ℕ∞):ContDiff ℝ n (analyticBoxProduct k):=by
  have h (i:Fin 4):ContDiff ℝ n (fun q:Momentum=>dirichletBox k (q i)):=
    (dirichletBox_contDiff k n).comp ((ContinuousLinearMap.proj i : Momentum→L[ℝ]ℝ).contDiff)
  unfold analyticBoxProduct
  have hh (s:Finset (Fin 4)):ContDiff ℝ n (fun q:Momentum=>∏ i∈s,dirichletBox k (q i)):=by
    induction s using Finset.induction_on with
    | empty=>simp; exact contDiff_const
    | @insert i s hi hs=>simpa only [Finset.prod_insert hi] using (h i).mul hs
  exact hh Finset.univ

theorem analyticBoxProduct_zero (k:ℕ):analyticBoxProduct k 0=1:=by
  unfold analyticBoxProduct
  simp [dirichletBox_zero]

end
end XuGap.NativeSmoothBandRegular947
#print axioms XuGap.NativeSmoothBandRegular947.wilsonW_contDiff
#print axioms XuGap.NativeSmoothBandRegular947.wilsonS2_contDiff
#print axioms XuGap.NativeSmoothBandRegular947.wilsonOmega_contDiff
#print axioms XuGap.NativeSmoothBandRegular947.wilsonW_even
#print axioms XuGap.NativeSmoothBandRegular947.wilsonOmega_even
#print axioms XuGap.NativeSmoothBandRegular947.even_fderiv_zero
#print axioms XuGap.NativeSmoothBandRegular947.wilsonDenom_zero
#print axioms XuGap.NativeSmoothBandRegular947.aliasArg_component_contDiff
#print axioms XuGap.NativeSmoothBandRegular947.aliasArg_contDiff
#print axioms XuGap.NativeSmoothBandRegular947.analyticBoxProduct_eq
#print axioms XuGap.NativeSmoothBandRegular947.analyticBoxProduct_contDiff
#print axioms XuGap.NativeSmoothBandRegular947.analyticBoxProduct_zero
