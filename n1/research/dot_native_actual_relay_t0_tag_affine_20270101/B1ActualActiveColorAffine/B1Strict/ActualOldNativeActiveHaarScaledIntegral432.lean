import ActualOldNativePauliProductLebesgueDensity432
import ActualOldNativeActiveColorVolume432
import ActualOldNativeFiniteScaleLebesgue432
/-! Actual original active link Haar change of coordinates: the
true link×color roster, literal relative exp, exact Pauli density
and physical scalar g, with unmodified positive hemisphere cut.
The base here is bare Haar on active fixed-replica links. No
interacting probability/target-law transfer is asserted. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.Sprint19
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000
variable (N M:ℕ+)(L:ℕ)
local instance b1ActHaarN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ActHaarM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1ActHaarMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed](sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M L sites r tree
local notation "Jact"=>NativeActiveLinkSlot432 N M L sites r tree
local instance b1ActHaarEq : DecidableEq Iact:=Classical.decEq _
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M L sites r tree
theorem actualOldNativeActiveColorCurryScale432 (g:ℝ)(z:Iact→ℝ):
    curryAct (g•z)=g•(curryAct z):=by
  funext e c
  rfl
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
theorem actualOldNativeActiveHaarScaledIntegral432
    (q:Jact→SU2)(F:(Jact→SU2)→E)(hF:StronglyMeasurable F)(g:ℝ)(hg:0<g):
    (∫ U,F U ∂((Measure.pi fun _:Jact=>XuGap.ActualSU2HaarU01.haar).restrict
      (actualOldNativeRelativeProductHemisphere432 q))) =
    g^(3*(actualOldNativeActiveLinks432 N M L sites r tree).card) •
      (∫ z:Iact→ℝ,
        (Set.univ.pi (fun _:Jact=>lieOpenBall)).indicator
          (fun w=>(∏e:Jact,actualOldNativePauliDensity432 (w e)) •
            F (actualOldNativeRelativeProductExp432 q w))
          (g•curryAct z)):=by
  let cap:Set (Jact→Fin 3→ℝ):=Set.univ.pi (fun _:Jact=>lieOpenBall)
  let h:(Jact→Fin 3→ℝ)→E:=fun w=>(∏e:Jact,actualOldNativePauliDensity432 (w e)) •
    F (actualOldNativeRelativeProductExp432 q w)
  have hcap:MeasurableSet cap:=MeasurableSet.pi countable_univ fun _ _=>lieOpenBall_measurable
  have hh:StronglyMeasurable h:=by
    apply StronglyMeasurable.smul _ (hF.comp_measurable (actualOldNativeRelativeProductExpMeasurable432 q))
    exact (Finset.measurable_prod _ fun e _=>actualOldNativePauliDensityMeasurable432.comp
      (measurable_pi_apply e)).stronglyMeasurable
  let f:(Iact→ℝ)→E:=cap.indicator h∘curryAct
  have hf:StronglyMeasurable f:=(hh.indicator hcap).comp_measurable (curryAct).measurable
  rw [actualOldNativeRelativeProductLebesgueIntegral432 q F hF]
  change (∫ w in cap,h w)=_
  rw [←integral_indicator hcap,←(actualOldNativeActiveColorVolume432 N M L sites r tree).integral_comp']
  change (∫ z,f z)=_
  rw [actualOldNativeFiniteScaleLebesgue432 g hg f hf,actualOldNativePhysicalActiveColorCount432 N M L sites r tree]
  simp only [f,Function.comp_apply,actualOldNativeActiveColorCurryScale432] <;> rfl
theorem actualOldNativeActiveHaarAffineIntegral432
    (q:Jact→SU2)(F:(Jact→SU2)→E)(hF:StronglyMeasurable F)(g:ℝ)(hg:0<g)(mean:Iact→ℝ):
    (∫ U,F U ∂((Measure.pi fun _:Jact=>XuGap.ActualSU2HaarU01.haar).restrict
      (actualOldNativeRelativeProductHemisphere432 q))) =
    g^(3*(actualOldNativeActiveLinks432 N M L sites r tree).card) •
      (∫ z:Iact→ℝ,
        (Set.univ.pi (fun _:Jact=>lieOpenBall)).indicator
          (fun w=>(∏e:Jact,actualOldNativePauliDensity432 (w e)) •
            F (actualOldNativeRelativeProductExp432 q w))
          (curryAct (mean+g•z))):=by
  let cap:Set (Jact→Fin 3→ℝ):=Set.univ.pi (fun _:Jact=>lieOpenBall)
  let h:(Jact→Fin 3→ℝ)→E:=fun w=>(∏e:Jact,actualOldNativePauliDensity432 (w e)) •
    F (actualOldNativeRelativeProductExp432 q w)
  have hcap:MeasurableSet cap:=MeasurableSet.pi countable_univ fun _ _=>lieOpenBall_measurable
  have hh:StronglyMeasurable h:=by
    apply StronglyMeasurable.smul _ (hF.comp_measurable (actualOldNativeRelativeProductExpMeasurable432 q))
    exact (Finset.measurable_prod _ fun e _=>actualOldNativePauliDensityMeasurable432.comp
      (measurable_pi_apply e)).stronglyMeasurable
  let f:(Iact→ℝ)→E:=cap.indicator h∘curryAct
  have hf:StronglyMeasurable f:=(hh.indicator hcap).comp_measurable (curryAct).measurable
  rw [actualOldNativeRelativeProductLebesgueIntegral432 q F hF]
  change (∫ w in cap,h w)=_
  rw [←integral_indicator hcap,←(actualOldNativeActiveColorVolume432 N M L sites r tree).integral_comp']
  change (∫ z,f z)=_
  rw [actualOldNativeFiniteAffineLebesgue432 g hg mean f hf,actualOldNativePhysicalActiveColorCount432 N M L sites r tree]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveHaarScaledIntegral432

#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveHaarAffineIntegral432
