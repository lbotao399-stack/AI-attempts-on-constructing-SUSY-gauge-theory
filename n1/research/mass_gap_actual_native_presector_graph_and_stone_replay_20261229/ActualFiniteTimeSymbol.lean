import XuGap.ActualReadSmoothGraph
import XuGap.ContinuumDomain

noncomputable section
open Filter Topology
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S:JointSpectrum H)
theorem actualBoundedSymbol_add {f g:FourMomentum→ℂ} (hf:BoundedSymbol f)
    (hg:BoundedSymbol g):BoundedSymbol (fun p=>f p+g p):=by
  obtain ⟨hfM,K,hK⟩:=hf
  obtain ⟨hgM,L,hL⟩:=hg
  exact ⟨hfM.add hgM,K+L,fun p=>(norm_add_le _ _).trans (add_le_add (hK p) (hL p))⟩
omit [CompleteSpace H] in
theorem actualJointRead_add {f g:FourMomentum→ℂ} (hf:BoundedSymbol f)
    (hg:BoundedSymbol g):S.read (fun p=>f p+g p)=S.read f+S.read g:=by
  have hng:BoundedSymbol (fun p=> (-1:ℂ)*g p):=by
    refine ⟨measurable_const.mul hg.1,?_⟩
    obtain ⟨K,hK⟩:=hg.2
    exact ⟨K,fun p=>by simpa using hK p⟩
  have he:(fun p=>f p+g p)=(fun p=>f p-(-1:ℂ)*g p):=by
    funext p
    ring
  rw [he,S.sub hf hng,S.scale (-1) hg,neg_one_smul,sub_neg_eq_add]
def actualFiniteTimeSymbol (N:ℕ) (c:ℕ→ℂ) (t:ℕ→ℝ) (p:FourMomentum):ℂ:=
  ∑ k∈Finset.range N,c k*translationWave (t k•coordinateAxis 0) p
theorem actualFiniteTimeSymbol_bounded (N:ℕ) (c:ℕ→ℂ) (t:ℕ→ℝ):
    BoundedSymbol (actualFiniteTimeSymbol N c t):=by
  have hTerm(k:ℕ):BoundedSymbol (fun p=>c k*translationWave (t k•coordinateAxis 0) p):=by
    refine ⟨measurable_const.mul (translationWave_bounded _).1,?_⟩
    obtain ⟨K,hK⟩:=(translationWave_bounded (t k•coordinateAxis 0)).2
    exact ⟨‖c k‖*K,fun p=>by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK p) (norm_nonneg _)⟩
  induction N with
  | zero => exact ⟨measurable_const,0,by simp [actualFiniteTimeSymbol]⟩
  | succ N ih =>
      rw [show actualFiniteTimeSymbol (N+1) c t=
        (fun p=>actualFiniteTimeSymbol N c t p+c N*translationWave (t N•coordinateAxis 0) p) by
          funext p; simp [actualFiniteTimeSymbol,Finset.sum_range_succ]]
      exact actualBoundedSymbol_add ih (hTerm N)
omit [CompleteSpace H] in
theorem actualFiniteTimeSymbol_read (N:ℕ) (c:ℕ→ℂ) (t:ℕ→ℝ):
    S.read (actualFiniteTimeSymbol N c t)=∑ k∈Finset.range N,c k•S.U (t k•coordinateAxis 0):=by
  induction N with
  | zero => simpa [actualFiniteTimeSymbol] using S.zero
  | succ N ih =>
    have hf:=actualFiniteTimeSymbol_bounded N c t
    have hg:BoundedSymbol (fun p=>c N*translationWave (t N•coordinateAxis 0) p):=by
      refine ⟨measurable_const.mul (translationWave_bounded _).1,?_⟩
      obtain ⟨K,hK⟩:=(translationWave_bounded (t N•coordinateAxis 0)).2
      exact ⟨‖c N‖*K,fun p=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hK p) (norm_nonneg _)⟩
    rw [show actualFiniteTimeSymbol (N+1) c t=
      (fun p=>actualFiniteTimeSymbol N c t p+c N*translationWave (t N•coordinateAxis 0) p) by
        funext p; simp [actualFiniteTimeSymbol,Finset.sum_range_succ]]
    rw [actualJointRead_add S hf hg,ih,S.scale _ (translationWave_bounded _),Finset.sum_range_succ]
    rfl
theorem actualFiniteTimeSymbol_graphWord
    (F:ContinuumFields S.resolution ι)
    (hMove:∀ t:ℝ,∀ v:S.resolution.smooth,v∈F.generated→
      actualReadSmooth S (translationWave (t•coordinateAxis 0)) (translationWave_bounded _) v∈F.generated)
    (N:ℕ) (c:ℕ→ℂ) (t:ℕ→ℝ) (w:S.resolution.smooth) (hw:w∈F.generated):
    actualReadSmooth S (actualFiniteTimeSymbol N c t) (actualFiniteTimeSymbol_bounded N c t) w∈F.generated:=by
  have he:actualReadSmooth S (actualFiniteTimeSymbol N c t) (actualFiniteTimeSymbol_bounded N c t) w=
      ∑ k∈Finset.range N,c k•actualReadSmooth S (translationWave (t k•coordinateAxis 0))
        (translationWave_bounded _) w:=by
    apply Subtype.ext
    change S.read (actualFiniteTimeSymbol N c t) w=_
    rw [actualFiniteTimeSymbol_read]
    push_cast
    simp [actualReadSmooth,JointSpectrum.U,ContinuousLinearMap.sum_apply]
  rw [he]
  exact F.generated.sum_mem fun k _=>F.generated.smul_mem (c k) (hMove _ _ hw)
#print axioms XuGap.actualBoundedSymbol_add
#print axioms XuGap.actualJointRead_add
#print axioms XuGap.actualFiniteTimeSymbol_bounded
#print axioms XuGap.actualFiniteTimeSymbol_read
#print axioms XuGap.actualFiniteTimeSymbol_graphWord
end XuGap
