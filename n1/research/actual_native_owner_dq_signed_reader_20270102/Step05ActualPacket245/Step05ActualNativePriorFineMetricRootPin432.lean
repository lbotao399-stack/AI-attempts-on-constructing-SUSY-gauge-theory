import Step05ActualNativeFineP3P4RootTensor432
import Step05ActualNativePriorQuarticCoverSum432
import Step05ActualNativeRootPinAlgebra432

/-! Literal original inherited weighted bank estimates at the true
fine periodic metric L=1, not at an artificial lattice. These are
exact original C3 leading, C3 quartic, and C4 leading populations. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N:ℕ+)
local instance priorFineN:NeZero N.val:=⟨N.ne_zero⟩
local instance priorFineMetric:PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "R"=>Site N.val
local notation "r0"=>nativeCenteredParent (m:=N.val) 1
local notation "i0"=>rawTopNativeFineTensorAnchor432 (n:=N.val) (m:=N.val) 1

def rawTopNativePriorC3LeadingBudget432(u:ℝ)(bank:RawTopDirectC3Bank432):ℝ:=
    (rawTopNativePriorLeadingUniformLeafCap432 u)^3*
      (∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),|bank a.2 a.1.1 a.1.2| *
        Real.exp (u*(rawTopActualC3RouteLength432 a.2:ℝ)))

def rawTopNativePriorC3QuarticBudget432(u:ℝ)(bank:RawTopDirectC3Bank432):ℝ:=
    3*(rawTopNativePriorQuarticUniformLeafCap432 u)^3*
      (∑'a:RawTopActualC3Label432×(Fin 2→LiftVector),|bank a.2 a.1.1 a.1.2| *
        Real.exp (u*(rawTopActualC3RouteLength432 a.2:ℝ)))

def rawTopNativePriorC4LeadingBudget432(u:ℝ)(bank:RawTopDirectC4Bank432):ℝ:=
    (rawTopNativePriorLeadingUniformLeafCap432 u)^4*
      (∑'a:RawTopActualC4Label432×(Fin 3→LiftVector),|bank a.2 a.1.1 a.1.2| *
        Real.exp (u*(rawTopActualC4RouteLength432 a.2:ℝ)))

theorem rawTopNativePriorFineMetricC3LeadingRootPin432(u:ℝ)(hu:0<u)(bank:RawTopDirectC3Bank432)(h:rawTopActualC3PriorWeighted432 bank u):
    rawTopNativeRootPinBound432 r0 i0 (rawTopNativeJetAbsorbRate432 u 1)
      (rawTopNativeActualC3PriorLeadingTensor432 (N:=N) bank) (rawTopNativePriorC3LeadingBudget432 u bank):=by
  have h0:=rawTopNativeActualC3PriorLeadingTensorMass432 (N:=N) (M:=N) 1 (by simp) u hu bank h
  have hR(x:R):∑q:Fin 3→S,rawTopNativeTensorRootWeight432 r0 i0 (rawTopNativeJetAbsorbRate432 u 1)
      (rawTopNativeActualC3PriorLeadingTensor432 (N:=N) bank) x q≤rawTopNativePriorC3LeadingBudget432 u bank:=by
    refine (le_of_eq ?_).trans (h0.1 x)
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _
  refine ⟨(Finset.sum_nonneg (fun q _=>by unfold rawTopNativeTensorRootWeight432;positivity)).trans (hR (Classical.choice inferInstance)),hR,?_⟩
  intro s q0
  refine (le_of_eq ?_).trans (h0.2 s q0)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q s=q0
  · rw [if_pos hq,if_pos hq]
    exact mul_comm _ _
  · rw [if_neg hq,if_neg hq]

theorem rawTopNativePriorFineMetricC3QuarticRootPin432(u:ℝ)(hu:0<u)(bank:RawTopDirectC3Bank432)(h:rawTopActualC3PriorWeighted432 bank u):
    rawTopNativeRootPinBound432 r0 i0 (rawTopNativeJetAbsorbRate432 u 2)
      (rawTopNativeActualC3PriorQuarticTensor432 (N:=N) bank) (rawTopNativePriorC3QuarticBudget432 u bank):=by
  have h0:=rawTopNativeActualC3PriorQuarticTensorMass432 (N:=N) (M:=N) 1 (by simp) u hu bank h
  have hR(x:R):∑q:Fin 4→S,rawTopNativeTensorRootWeight432 r0 i0 (rawTopNativeJetAbsorbRate432 u 2)
      (rawTopNativeActualC3PriorQuarticTensor432 (N:=N) bank) x q≤rawTopNativePriorC3QuarticBudget432 u bank:=by
    refine (le_of_eq ?_).trans (h0.1 x)
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _
  refine ⟨(Finset.sum_nonneg (fun q _=>by unfold rawTopNativeTensorRootWeight432;positivity)).trans (hR (Classical.choice inferInstance)),hR,?_⟩
  intro s q0
  refine (le_of_eq ?_).trans (h0.2 s q0)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q s=q0
  · rw [if_pos hq,if_pos hq]
    exact mul_comm _ _
  · rw [if_neg hq,if_neg hq]

theorem rawTopNativePriorFineMetricC4LeadingRootPin432(u:ℝ)(hu:0<u)(bank:RawTopDirectC4Bank432)(h:rawTopActualC4PriorWeighted432 bank u):
    rawTopNativeRootPinBound432 r0 i0 (rawTopNativeJetAbsorbRate432 u 1)
      (rawTopNativeActualC4PriorLeadingTensor432 (N:=N) bank) (rawTopNativePriorC4LeadingBudget432 u bank):=by
  have h0:=rawTopNativeActualC4PriorLeadingTensorMass432 (N:=N) (M:=N) 1 (by simp) u hu bank h
  have hR(x:R):∑q:Fin 4→S,rawTopNativeTensorRootWeight432 r0 i0 (rawTopNativeJetAbsorbRate432 u 1)
      (rawTopNativeActualC4PriorLeadingTensor432 (N:=N) bank) x q≤rawTopNativePriorC4LeadingBudget432 u bank:=by
    refine (le_of_eq ?_).trans (h0.1 x)
    apply Finset.sum_congr rfl
    intro q _
    exact mul_comm _ _
  refine ⟨(Finset.sum_nonneg (fun q _=>by unfold rawTopNativeTensorRootWeight432;positivity)).trans (hR (Classical.choice inferInstance)),hR,?_⟩
  intro s q0
  refine (le_of_eq ?_).trans (h0.2 s q0)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q s=q0
  · rw [if_pos hq,if_pos hq]
    exact mul_comm _ _
  · rw [if_neg hq,if_neg hq]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorFineMetricC3LeadingRootPin432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorFineMetricC3QuarticRootPin432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorFineMetricC4LeadingRootPin432
