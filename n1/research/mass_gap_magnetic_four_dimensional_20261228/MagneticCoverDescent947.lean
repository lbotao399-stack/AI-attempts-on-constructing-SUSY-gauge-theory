import XuGap.MagneticMixedDerivatives947
namespace XuGap.MagneticCoverDescent947
noncomputable section
open Topology XuGap.MagneticMixedDerivatives947
abbrev RealRect := (ℝ×ℝ)×(ℝ×ℝ)
abbrev HaarRect := (ℝ×UnitAddCircle)×(ℝ×UnitAddCircle)

def realHomeo : MagCoord ≃ₜ RealRect where
  toFun x := ((x 0,x 1),(x 2,x 3))
  invFun z := ![z.1.1,z.1.2,z.2.1,z.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv z := rfl
  continuous_toFun := ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk
    ((continuous_apply 2).prodMk (continuous_apply 3))
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

def chart (x:MagCoord) : HaarRect :=
  ((x 0,(x 1:UnitAddCircle)),(x 2,(x 3:UnitAddCircle)))

theorem chart_continuous : Continuous chart :=
  ((continuous_apply 0).prodMk ((AddCircle.continuous_mk' 1).comp (continuous_apply 1))).prodMk
    ((continuous_apply 2).prodMk ((AddCircle.continuous_mk' 1).comp (continuous_apply 3)))

theorem chart_surjective : Function.Surjective chart := by
  intro z
  obtain ⟨a,_,ha⟩ := AddCircle.eq_coe_Ico z.1.2
  obtain ⟨b,_,hb⟩ := AddCircle.eq_coe_Ico z.2.2
  refine ⟨![z.1.1,a,z.2.1,b],?_⟩
  change ((z.1.1,(a:UnitAddCircle)),(z.2.1,(b:UnitAddCircle)))=z
  rw [ha,hb]

/-- The actual cover-to-two-unit-Haar-circles chart is a quotient map
with no chosen measurable fundamental branch. -/
theorem chart_quotient : IsQuotientMap chart := by
  have hc : IsOpenMap (fun t:ℝ=>(t:UnitAddCircle)) := QuotientAddGroup.isOpenMap_coe
  have ho : IsOpenMap (Prod.map (id:ℝ→ℝ) (fun t:ℝ=>(t:UnitAddCircle))) := IsOpenMap.id.prodMap hc
  have hp := ho.prodMap ho
  have he : chart=Prod.map (Prod.map (id:ℝ→ℝ) (fun t:ℝ=>(t:UnitAddCircle)))
      (Prod.map (id:ℝ→ℝ) (fun t:ℝ=>(t:UnitAddCircle))) ∘ realHomeo := rfl
  have hopen : IsOpenMap chart := he.symm ▸ hp.comp realHomeo.isOpenMap
  exact hopen.isQuotientMap chart_continuous chart_surjective

variable {E:Type*} [TopologicalSpace E]

omit [TopologicalSpace E] in
/-- Two real unit-period seam conditions are sufficient to descend the
cover function. Keep the magnetic x seams separate. -/
theorem cover_fiber_constant (f:MagCoord→E)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x)
    (x y:MagCoord) (h:chart x=chart y) :
    f x=f y := by
  have h0 := congrArg (fun z:HaarRect=>z.1.1) h
  have h2 := congrArg (fun z:HaarRect=>z.2.1) h
  have hy1 := congrArg (fun z:HaarRect=>z.1.2) h
  have hy3 := congrArg (fun z:HaarRect=>z.2.2) h
  change x 0=y 0 at h0
  change x 2=y 2 at h2
  change (x 1:UnitAddCircle)=(y 1:UnitAddCircle) at hy1
  change (x 3:UnitAddCircle)=(y 3:UnitAddCircle) at hy3
  let g1 (t:ℝ):E := f ![x 0,t,x 2,x 3]
  have hp1 : Function.Periodic g1 1 := by
    intro t
    unfold g1
    have he : (![x 0,t,x 2,x 3]:MagCoord)+e 1=![x 0,t+1,x 2,x 3] := by
      funext i
      fin_cases i <;> simp [e,Pi.single_apply]
    rw [←he,h1]
  have hval1 := congrArg hp1.lift hy1
  simp only [Function.Periodic.lift_coe] at hval1
  let g3 (t:ℝ):E := f ![x 0,y 1,x 2,t]
  have hp3 : Function.Periodic g3 1 := by
    intro t
    unfold g3
    have he : (![x 0,y 1,x 2,t]:MagCoord)+e 3=![x 0,y 1,x 2,t+1] := by
      funext i
      fin_cases i <;> simp [e,Pi.single_apply]
    rw [←he,h3]
  have hval3 := congrArg hp3.lift hy3
  simp only [Function.Periodic.lift_coe] at hval3
  have hx : (![(x 0),x 1,x 2,x 3]:MagCoord)=x := by funext i; fin_cases i <;> rfl
  have hy : (![(x 0),y 1,x 2,y 3]:MagCoord)=y := by rw [h0,h2]; funext i; fin_cases i <;> rfl
  unfold g1 at hval1
  unfold g3 at hval3
  rw [hx] at hval1
  rw [hy] at hval3
  exact hval1.trans hval3

def descend (f:MagCoord→E) (z:HaarRect) : E :=
  f (Classical.choose (chart_surjective z))

omit [TopologicalSpace E] in
theorem descend_chart (f:MagCoord→E)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) (x:MagCoord) :
    descend f (chart x)=f x := by
  unfold descend
  exact cover_fiber_constant f h1 h3 _ _ (Classical.choose_spec (chart_surjective (chart x)))

/-- Continuous periodic cover sections induce actual continuous magnetic
rectangle sections. This will be used for all derivative kernels too. -/
theorem descend_continuous (f:MagCoord→E) (hf:Continuous f)
    (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) :
    Continuous (descend f) := by
  apply chart_quotient.continuous_iff.mpr
  have he : descend f ∘ chart=f := by funext x; exact descend_chart f h1 h3 x
  rw [he]
  exact hf

end
end XuGap.MagneticCoverDescent947
#print axioms XuGap.MagneticCoverDescent947.chart_continuous
#print axioms XuGap.MagneticCoverDescent947.chart_surjective
#print axioms XuGap.MagneticCoverDescent947.chart_quotient
#print axioms XuGap.MagneticCoverDescent947.cover_fiber_constant
#print axioms XuGap.MagneticCoverDescent947.descend_chart
#print axioms XuGap.MagneticCoverDescent947.descend_continuous
