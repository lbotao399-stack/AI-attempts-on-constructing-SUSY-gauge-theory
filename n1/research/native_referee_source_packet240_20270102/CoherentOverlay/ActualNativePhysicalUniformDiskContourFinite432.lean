import ActualNativePhysicalUniformDiskContourPrice432
import ActualNativePhysicalStrongHalfProjection432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
theorem actualNativePhysicalGramUniformDiskBudgetFinite432(st pt bt ht:ActualNativeJetTriple432)(Z:ℝ)
    (hs:st.Finite)(hp:pt.Finite)(hb:bt.Finite)(hh:ht.Finite):
    (actualNativePhysicalGramUniformDiskBudget432 st pt bt ht Z).Finite:=by
  let w:ℂ:=Real.exp (Z/2)
  have hS:=ActualNativeJetTriple432.finite_scale hs w
  have hRF:=ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_add ActualNativeJetTriple432.finite_one hS) hb
  have hRG:=ActualNativeJetTriple432.finite_add hS ActualNativeJetTriple432.finite_one
  have hHc:=ActualNativeJetTriple432.finite_add ActualNativeJetTriple432.finite_one (ActualNativeJetTriple432.finite_scale hh (-1))
  exact ActualNativeJetTriple432.finite_add
    (ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_mul hRF hp) hRF)
    (ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_mul hRG hHc) hRG)

theorem actualNativePhysicalCompressionUniformDiskContourBudgetFinite432(st pt bt ht at':ActualNativeJetTriple432)(Z Zζ:ℝ)
    (hs:st.Finite)(hp:pt.Finite)(hb:bt.Finite)(hh:ht.Finite)(ha:at'.Finite):
    (actualNativePhysicalCompressionUniformDiskContourBudget432 st pt bt ht at' Z Zζ).Finite:=by
  have hG:=actualNativePhysicalGramUniformDiskBudgetFinite432 st pt bt ht Z hs hp hb hh
  have hZ:ActualNativeJetTriple432.Finite (ENNReal.ofReal Zζ,0,0):=by simp [ActualNativeJetTriple432.Finite]
  exact ActualNativeJetTriple432.finite_mul (ActualNativeJetTriple432.finite_add hG hZ) ha

theorem actualNativePhysicalHalfProjectionJetBudgetFinite432(q:ActualNativeJetTriple432)(b c:ℝ≥0∞)
    (hq:q.Finite)(hb:b≠⊤)(hc:c≠⊤):
    (actualNativePhysicalHalfProjectionJetBudget432 q b c).Finite:=by
  have h:ActualNativeJetTriple432.Finite (2,2*(4*b),2*(4*c+32*b^2)):=by
    dsimp [ActualNativeJetTriple432.Finite]
    refine ⟨?_,?_,?_⟩ <;> finiteness
  exact ActualNativeJetTriple432.finite_scale
    (ActualNativeJetTriple432.finite_add ActualNativeJetTriple432.finite_one (ActualNativeJetTriple432.finite_mul hq h)) (1/2:ℂ)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCompressionUniformDiskContourBudgetFinite432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalHalfProjectionJetBudgetFinite432
