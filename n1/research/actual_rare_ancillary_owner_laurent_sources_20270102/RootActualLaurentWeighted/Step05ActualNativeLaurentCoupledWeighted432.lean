import Step05ActualNativeLaurentDependentSwapWeighted432
import Step05ActualNativeLaurentContractWeighted432
import Step05ActualNativeLaurentEvaluateWeighted432

/-! Exact original stationary C3/C4 coupled curvature lift keeps
positive weighted absolute Laurent summability. Every independent
and dependent original physical exterior lift/contract and evaluation
uses the literal numbered exponent roster, with width shrunk only by
dimension-fixed elementary operations. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

def rawTopNativeLaurentTensorAdmits432 {k:ℕ}(C:ActualStationaryTensorExterior432 k):Prop:=
  ∃η:ℝ,0<η∧rawTopNativeLaurentTensorWeighted432 C η

theorem rawTopNativeActualTensorDependentLiftWeightedExists432 {k:ℕ}(active:Finset (Fin k))
    (pivot:Fin k)(hp:pivot∈active)(C:ActualStationaryTensorExterior432 k)(hC:rawTopNativeLaurentTensorAdmits432 C):
    rawTopNativeLaurentTensorAdmits432 (actualTensorDependentLift432 active pivot C):=by
  obtain ⟨η,hη,hC⟩:=hC
  let w:ℝ:=η/(8*k+1)
  have hw:0<w:=by unfold w;positivity
  let D:=fun n S=>C (actualTensorDependentSwap432 active pivot n) S
  have hD:rawTopNativeLaurentTensorWeighted432 D w:=
    rawTopNativeActualLaurentDependentSwapWeighted432 active pivot hp C η hη hC
  let E:=actualTensorExteriorLiftAt432 pivot (Fin.last k) D
  have hE:rawTopNativeLaurentTensorWeighted432 E (w/2):=
    rawTopNativeActualTensorExteriorLiftWeighted432 pivot (Fin.last k) D w (w/2) (by positivity) (by linarith) hD
  refine ⟨(w/2)/(8*k+1),by positivity,?_⟩
  exact rawTopNativeActualLaurentDependentSwapWeighted432 active pivot hp E (w/2) (by positivity) hE

theorem rawTopNativeActualTensorExteriorLiftWeightedExists432 {k:ℕ}(g:Fin k)(s:Fin (k+1))
    (C:ActualStationaryTensorExterior432 k)(hC:rawTopNativeLaurentTensorAdmits432 C):
    rawTopNativeLaurentTensorAdmits432 (actualTensorExteriorLiftAt432 g s C):=by
  obtain ⟨η,hη,hC⟩:=hC
  exact ⟨η/2,by positivity,rawTopNativeActualTensorExteriorLiftWeighted432 g s C η (η/2) (by positivity) (by linarith) hC⟩

theorem rawTopNativeActualTensorExteriorContractWeightedExists432 {k:ℕ}(g:Fin k)(s:Fin (k+1))
    (C:ActualStationaryTensorExterior432 k)(hC:rawTopNativeLaurentTensorAdmits432 C):
    rawTopNativeLaurentTensorAdmits432 (actualTensorExteriorContractAt432 g s C):=by
  obtain ⟨η,hη,hC⟩:=hC
  exact ⟨η,hη,rawTopNativeActualTensorExteriorContractWeighted432 g s C η hη.le hC⟩

theorem rawTopNativeActualTensorDependentContractWeightedExists432 {k:ℕ}(active:Finset (Fin k))
    (C:ActualStationaryTensorExterior432 k)(hC:rawTopNativeLaurentTensorAdmits432 C):
    rawTopNativeLaurentTensorAdmits432 (actualTensorDependentContract432 active C):=by
  obtain ⟨η,hη,hC⟩:=hC
  exact ⟨η,hη,rawTopNativeActualTensorDependentContractWeighted432 active C η hη.le hC⟩

theorem rawTopNativeActualTensorEvaluateGroupWeightedExists432 {k:ℕ}(g:Fin k)
    (C:ActualStationaryTensorExterior432 k)(hC:rawTopNativeLaurentTensorAdmits432 C):
    rawTopNativeLaurentTensorAdmits432 (actualTensorEvaluateGroup432 g C):=by
  obtain ⟨η,hη,hC⟩:=hC
  exact ⟨η,hη,rawTopNativeActualTensorEvaluateGroupWeighted432 g C η hη.le hC⟩

theorem rawTopNativeLaurentTensorSubWeightedExists432 {k:ℕ}(C D:ActualStationaryTensorExterior432 k)
    (hC:rawTopNativeLaurentTensorAdmits432 C)(hD:rawTopNativeLaurentTensorAdmits432 D):
    rawTopNativeLaurentTensorAdmits432 (fun n S=>C n S-D n S):=by
  obtain ⟨η,hη,hC⟩:=hC
  obtain ⟨ζ,hζ,hD⟩:=hD
  exact ⟨min η ζ,lt_min hη hζ,rawTopNativeLaurentTensorSubWeighted432 C D (min η ζ)
    (rawTopNativeLaurentTensorShrink432 C η (min η ζ) (min_le_left _ _) hC)
    (rawTopNativeLaurentTensorShrink432 D ζ (min η ζ) (min_le_right _ _) hD)⟩

theorem rawTopNativeActualC3CoupledLaurentWeighted432(C:ActualStationaryTensorExterior432 2)
    (hC:rawTopNativeLaurentTensorAdmits432 C):
    rawTopNativeLaurentTensorAdmits432 (actualStationaryC3CoupledLaurentLift432 C):=by
  let all:Finset (Fin 2):=Finset.univ
  let reduced:Finset (Fin 2):={0}
  let a:=actualTensorDependentLift432 all 1 C
  let b:=actualTensorExteriorContractAt432 1 1 a
  let c:=actualTensorDependentLift432 all 1 b
  let c0:=actualTensorEvaluateGroup432 1 c
  let e:=actualTensorDependentLift432 reduced 0 c0
  let f:=actualTensorExteriorLiftAt432 1 1 (fun n S=>c n S-actualTensorDependentContract432 all e n S)
  let v:=fun n S=>a n S-actualTensorDependentContract432 all f n S
  have ha:=rawTopNativeActualTensorDependentLiftWeightedExists432 all 1 (by simp [all]) C hC
  have hb:=rawTopNativeActualTensorExteriorContractWeightedExists432 1 1 a ha
  have hc:=rawTopNativeActualTensorDependentLiftWeightedExists432 all 1 (by simp [all]) b hb
  have hc0:=rawTopNativeActualTensorEvaluateGroupWeightedExists432 1 c hc
  have he:=rawTopNativeActualTensorDependentLiftWeightedExists432 reduced 0 (by simp [reduced]) c0 hc0
  have hf:=rawTopNativeActualTensorExteriorLiftWeightedExists432 1 1 _
    (rawTopNativeLaurentTensorSubWeightedExists432 c _ hc (rawTopNativeActualTensorDependentContractWeightedExists432 all e he))
  have hv:=rawTopNativeLaurentTensorSubWeightedExists432 a _ ha (rawTopNativeActualTensorDependentContractWeightedExists432 all f hf)
  exact rawTopNativeActualTensorExteriorLiftWeightedExists432 1 1 _
    (rawTopNativeActualTensorExteriorLiftWeightedExists432 0 0 v hv)

theorem rawTopNativeActualC4CoupledLaurentWeighted432(C:ActualStationaryTensorExterior432 3)
    (hC:rawTopNativeLaurentTensorAdmits432 C):
    rawTopNativeLaurentTensorAdmits432 (actualStationaryC4CoupledLaurentLift432 C):=by
  let all:Finset (Fin 3):=Finset.univ
  let reduced:Finset (Fin 3):={0,1}
  let a:=actualTensorDependentLift432 all 2 C
  let b:=actualTensorExteriorContractAt432 2 2 a
  let c:=actualTensorDependentLift432 all 2 b
  let c0:=actualTensorEvaluateGroup432 2 c
  let e:=actualTensorDependentLift432 reduced 1 c0
  let f:=actualTensorExteriorLiftAt432 2 2 (fun n S=>c n S-actualTensorDependentContract432 all e n S)
  let v:=fun n S=>a n S-actualTensorDependentContract432 all f n S
  have ha:=rawTopNativeActualTensorDependentLiftWeightedExists432 all 2 (by simp [all]) C hC
  have hb:=rawTopNativeActualTensorExteriorContractWeightedExists432 2 2 a ha
  have hc:=rawTopNativeActualTensorDependentLiftWeightedExists432 all 2 (by simp [all]) b hb
  have hc0:=rawTopNativeActualTensorEvaluateGroupWeightedExists432 2 c hc
  have he:=rawTopNativeActualTensorDependentLiftWeightedExists432 reduced 1 (by simp [reduced]) c0 hc0
  have hf:=rawTopNativeActualTensorExteriorLiftWeightedExists432 2 2 _
    (rawTopNativeLaurentTensorSubWeightedExists432 c _ hc (rawTopNativeActualTensorDependentContractWeightedExists432 all e he))
  have hv:=rawTopNativeLaurentTensorSubWeightedExists432 a _ ha (rawTopNativeActualTensorDependentContractWeightedExists432 all f hf)
  exact rawTopNativeActualTensorExteriorLiftWeightedExists432 2 2 _
    (rawTopNativeActualTensorExteriorLiftWeightedExists432 1 1 _
      (rawTopNativeActualTensorExteriorLiftWeightedExists432 0 0 v hv))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3CoupledLaurentWeighted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4CoupledLaurentWeighted432
