import Step05ActualOriginalPhysicalFaceDerivative432
import Step05ActualOriginalScalarTaylorOperations432

noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopActualOriginalFAnalytic432(A:RawTopPhysicalPotential432 N.val)
    (e:Site N.val×HistTwo×Fin 3):AnalyticAt ℝ (rawTopOriginalActualFineFValue432 N A e) 0:=by
  apply rawTopOriginalPhysicalScalarAnalytic432 _ (rawTopOrdinaryPhysicalFineTaylorF432 N A e) 1 (by norm_num)
  · exact rawTopOriginalActualFineFMass432 N A e 1 (by norm_num)
  · intro w _
    exact (rawTopPhysicalFaceSeries432 A w e.1 (orderedFaceAxis e.2.1 0)
      (orderedFaceAxis e.2.1 1) e.2.2).tsum_eq.symm

theorem rawTopActualOriginalEAnalytic432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3)(B:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)
    (hBound:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)
    (hu:2*(r:ℝ)*B≤actualOldHistUniformContourWidth432 J κmin row/4):
    AnalyticAt ℝ (rawTopOriginalActualEllValue432 N steps row A e) 0:=by
  apply rawTopOriginalPhysicalScalarAnalytic432 _ (rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e) r hr
  · exact rawTopOriginalUniformEllCoefficientMass432 N J steps hA hJ κmin hmin hκ row hRow
      A e B (r:ℝ) hB r.coe_nonneg hBound hu
  · intro w hw
    have hwr : |w|≤(r:ℝ):=by
      rw [mem_eball_zero_iff] at hw
      exact le_of_lt (by exact_mod_cast hw)
    exact rawTopOriginalUniformEllPhysicalSeries432 N J steps hA hJ κmin hmin hκ row hRow
      A e B w hB hBound
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwr (by norm_num)) hB).trans hu)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalFAnalytic432
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalEAnalytic432
