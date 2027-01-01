import ActualHistoryUniformEllTube432
import ActualPositiveContourReality432
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! The actual ell entry descends continuously from its original
closed physical momentum cube to the unit additive 4-torus.
Only the true local ±π seam is used, not global principal split
periodicity or an arbitrary continuous torus function. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Function
open scoped BigOperators

abbrev ActualPhysicalClosedMomentum432:Type:={p:Momentum//p∈physicalMomentumBox}

def actualPhysicalTorusProject432 (p:ActualPhysicalClosedMomentum432):
    UnitAddTorus (Fin 4):=
  fun i=>((p.val i/(2*Real.pi):ℝ):UnitAddCircle)

theorem actualPhysicalTorusProjectSurjective432:
    Surjective actualPhysicalTorusProject432:=by
  intro x
  have h:∀i:Fin 4,∃u:ℝ,u∈Icc (-1/2:ℝ) (1/2) ∧ (u:UnitAddCircle)=x i:=by
    intro i
    have hi:x i∈(QuotientAddGroup.mk '' Icc (-1/2:ℝ) ((-1/2:ℝ)+1):Set UnitAddCircle):=by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ _
    obtain ⟨u,hu,he⟩:=hi
    refine ⟨u,?_,he⟩
    convert hu using 1 <;> norm_num
  choose u hu he using h
  have hp:(fun i:Fin 4=>2*Real.pi*u i)∈physicalMomentumBox:=by
    intro i
    constructor <;> nlinarith [(hu i).1,(hu i).2,Real.pi_pos,
      mul_nonneg (sub_nonneg.mpr (hu i).1) Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr (hu i).2) Real.pi_pos.le]
  refine ⟨⟨_,hp⟩,?_⟩
  funext i
  unfold actualPhysicalTorusProject432
  have hpi:(2*Real.pi:ℝ)≠0:=by positivity
  rw [show 2*Real.pi*u i/(2*Real.pi)=u i by field_simp [hpi]]
  exact he i

theorem actualPhysicalTorusProjectContinuous432:
    Continuous actualPhysicalTorusProject432:=by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1:ℝ)).comp
    (((continuous_apply i).comp continuous_subtype_val).div_const (2*Real.pi))

theorem actualPhysicalBoxCompact432:IsCompact physicalMomentumBox:=by
  rw [actualOrdinaryEllBoxEq432]
  exact isCompact_Icc

/-- Two true closed-box representatives can differ coordinatewise
only by zero or a single reciprocal ±2π seam. -/
theorem actualPhysicalTorusFiberCoord432 (p q:ActualPhysicalClosedMomentum432)
    (h:actualPhysicalTorusProject432 p=actualPhysicalTorusProject432 q)(i:Fin 4):
    q.val i=p.val i ∨ q.val i=p.val i+2*Real.pi ∨ p.val i=q.val i+2*Real.pi:=by
  have hi:=congrFun h i
  change ((p.val i/(2*Real.pi):ℝ):UnitAddCircle)=
    ((q.val i/(2*Real.pi):ℝ):UnitAddCircle) at hi
  have hz:((q.val i/(2*Real.pi)-p.val i/(2*Real.pi):ℝ):UnitAddCircle)=0:=by
    rw [AddCircle.coe_sub,hi,sub_self]
  obtain ⟨n,hn⟩:∃n:ℤ,n • (1:ℝ)=q.val i/(2*Real.pi)-p.val i/(2*Real.pi):=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  have hpi:0<2*Real.pi:=by positivity
  have hr:(n:ℝ)*(2*Real.pi)=q.val i-p.val i:=by
    rw [zsmul_eq_mul,mul_one] at hn
    field_simp [hpi.ne'] at hn
    linarith
  have hnL:(-1:ℝ)≤(n:ℝ):=by
    apply (le_of_mul_le_mul_right _ hpi)
    linarith [(q.property i).1,(p.property i).2]
  have hnU:(n:ℝ)≤1:=by
    apply (le_of_mul_le_mul_right _ hpi)
    linarith [(q.property i).2,(p.property i).1]
  have hnl:(-1:ℤ)≤n:=by exact_mod_cast hnL
  have hnu:n≤1:=by exact_mod_cast hnU
  have hcases:n=0∨n=1∨n=-1:=by omega
  rcases hcases with rfl|rfl|rfl
  · left; norm_num at hr; linarith
  · right; left; norm_num at hr; linarith
  · right; right; norm_num at hr; linarith

def actualEllPhysicalBoxValue432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(a b:HistTwo)(p:Momentum):ℂ:=
  actualEllSymbol (actualDiagonalHistory steps) row.σfine row.cdfine row.fineRoot
    (fun i=>(p i:ℂ)) a b

theorem actualPhysicalBoxEmbedTube432 (w:ℝ)(hw:0<w)(p:Momentum)(hp:p∈physicalMomentumBox):
    (fun i=>(p i:ℂ))∈actualHistoryComplexBox432 w:=by
  intro i
  exact ⟨by simpa using (abs_le.mpr (hp i)).trans_lt (by linarith : Real.pi<Real.pi+w),
    by simp [hw]⟩

theorem actualEllBoxOneCoordSeam432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(w:ℝ)(hw:0<w)
    (hH:ActualRegularHistoryHLocalSeam432 steps w)(a b:HistTwo)
    (p q:Momentum)(hp:p∈physicalMomentumBox)(hq:q∈physicalMomentumBox)(i:Fin 4)
    (hSame:∀j,j≠i→q j=p j)
    (hi:q i=p i+2*Real.pi):
    actualEllPhysicalBoxValue432 steps row a b q=actualEllPhysicalBoxValue432 steps row a b p:=by
  have he:actualHistoryMomentumTranslate432 (fun j=>(p j:ℂ)) (Pi.single i 1)=
      (fun j=>(q j:ℂ)):=by
    funext j
    by_cases h:j=i
    · subst j
      simp [actualHistoryMomentumTranslate432,hi] <;> ring
    · simp [actualHistoryMomentumTranslate432,Pi.single_apply,h,hSame j h]
  have h:=hH (fun j=>(p j:ℂ)) i
    (actualPhysicalBoxEmbedTube432 w hw p hp)
    (he.symm ▸ actualPhysicalBoxEmbedTube432 w hw q hq)
  have e:=actualEllSymbolSeamFromRegular432 (actualDiagonalHistory steps)
    row.σfine row.cdfine row.fineRoot (fun j=>(p j:ℂ)) (Pi.single i 1) h
  rw [he] at e
  exact congrFun (congrFun e a) b

/-- Fiber constancy by changing the four actual closed-box
coordinates one at a time. No artificial global seam. -/
theorem actualEllBoxFiberConst432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(w:ℝ)(hw:0<w)
    (hH:ActualRegularHistoryHLocalSeam432 steps w)(a b:HistTwo)
    (p q:ActualPhysicalClosedMomentum432)
    (h:actualPhysicalTorusProject432 p=actualPhysicalTorusProject432 q):
    actualEllPhysicalBoxValue432 steps row a b p.val=
      actualEllPhysicalBoxValue432 steps row a b q.val:=by
  classical
  let mix:Finset (Fin 4)→Momentum:=fun S i=>if i∈S then q.val i else p.val i
  have hm:∀S,mix S∈physicalMomentumBox:=by
    intro S i
    by_cases hi:i∈S <;> simp only [mix,hi,if_true,if_false]
    · exact q.property i
    · exact p.property i
  have hAll:∀S,actualEllPhysicalBoxValue432 steps row a b (mix S)=
      actualEllPhysicalBoxValue432 steps row a b p.val:=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp [mix]
    | @insert i S hi ih=>
      have hSame:∀j,j≠i→mix (insert i S) j=mix S j:=by
        intro j hj
        simp [mix,Finset.mem_insert,hj]
      have hpI:mix S i=p.val i:=by simp [mix,hi]
      have hqI:mix (insert i S) i=q.val i:=by simp [mix]
      rcases actualPhysicalTorusFiberCoord432 p q h i with he|he|he
      · have hEq:mix (insert i S)=mix S:=by
          funext j
          by_cases hj:j=i
          · subst j; rw [hqI,hpI,he]
          · exact hSame j hj
        rw [hEq,ih]
      · rw [←ih]
        apply actualEllBoxOneCoordSeam432 steps row w hw hH a b (mix S) (mix (insert i S))
          (hm _) (hm _) i hSame
        rw [hqI,hpI,he]
      · rw [←ih]
        symm
        apply actualEllBoxOneCoordSeam432 steps row w hw hH a b (mix (insert i S)) (mix S)
          (hm _) (hm _) i (fun j hj=>(hSame j hj).symm)
        rw [hqI,hpI,he]
  simpa [mix] using (hAll Finset.univ).symm

def actualPhysicalTorusRepresentative432 (x:UnitAddTorus (Fin 4)):
    ActualPhysicalClosedMomentum432:=
  Function.surjInv actualPhysicalTorusProjectSurjective432 x

theorem actualPhysicalTorusRepresentativeProject432 (x:UnitAddTorus (Fin 4)):
    actualPhysicalTorusProject432 (actualPhysicalTorusRepresentative432 x)=x:=
  Function.rightInverse_surjInv actualPhysicalTorusProjectSurjective432 x

theorem actualEllBoxValueContinuous432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (a b:HistTwo):
    ContinuousOn (actualEllPhysicalBoxValue432 steps row a b) physicalMomentumBox:=by
  have hw:0<actualHistUniformContourWidth432 J κmin row:=
    (actualDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0).1
  have hDiff:=actualDiagonalHistoryUniformEllDifferentiable432 J steps hA hJ κmin hmin hκ row hRow a b
  have hEmb:Continuous (fun p:Momentum=>fun i=>(p i:ℂ)):=by
    apply continuous_pi; intro i
    exact Complex.continuous_ofReal.comp (continuous_apply i)
  exact hDiff.continuousOn.comp hEmb.continuousOn
    (fun p hp=>actualPhysicalBoxEmbedTube432 _ hw p hp)

/-- The literal physical Fourier symbol on the unit torus, obtained
from actual local seam and actual analytic continuity on the cube. -/
def actualEllPhysicalTorus432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (a b:HistTwo):C(UnitAddTorus (Fin 4),ℂ) where
  toFun x:=actualEllPhysicalBoxValue432 steps row a b (actualPhysicalTorusRepresentative432 x).val
  continuous_toFun:=by
    letI:CompactSpace ActualPhysicalClosedMomentum432:=isCompact_iff_compactSpace.mp actualPhysicalBoxCompact432
    have hQ:Topology.IsQuotientMap actualPhysicalTorusProject432:=
      Topology.IsQuotientMap.of_surjective_continuous actualPhysicalTorusProjectSurjective432 actualPhysicalTorusProjectContinuous432
    apply hQ.continuous_iff.mpr
    have hH:=actualDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
    have hVal:Continuous (fun p:ActualPhysicalClosedMomentum432=>actualEllPhysicalBoxValue432 steps row a b p.val):=
      (actualEllBoxValueContinuous432 J steps hA hJ κmin hmin hκ row hRow a b).restrict
    convert hVal using 1
    funext x
    exact (actualEllBoxFiberConst432 steps row _ hH.1 hH.2.2.2 a b x
      (actualPhysicalTorusRepresentative432 (actualPhysicalTorusProject432 x))
      (actualPhysicalTorusRepresentativeProject432 _).symm).symm

theorem actualEllPhysicalTorusRead432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row)
    (a b:HistTwo)(p:ActualPhysicalClosedMomentum432):
    actualEllPhysicalTorus432 J steps hA hJ κmin hmin hκ row hRow a b
      (actualPhysicalTorusProject432 p)=actualEllPhysicalBoxValue432 steps row a b p.val:=by
  have hH:=actualDiagonalHistoryUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  exact (actualEllBoxFiberConst432 steps row _ hH.1 hH.2.2.2 a b p
    (actualPhysicalTorusRepresentative432 (actualPhysicalTorusProject432 p))
    (actualPhysicalTorusRepresentativeProject432 _).symm).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualEllPhysicalTorusRead432
