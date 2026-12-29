import PhysicalChargeGraph

/-!
# The joint kernel on maximal domains is precisely the given vacuum line
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

theorem real_vacuum (q : Charges g e) (z w : ℂ) :
    ((s.Ω : H),0) ∈ (q.realOp z w).unbounded.closure.graph := by
  have a (i) : q.physical.Q i s.Ω = 0 := (q.vacuum i).1
  have b (i) : q.physical.bar i s.Ω = 0 := (q.vacuum i).2
  have k : (q.realOp z w).act s.Ω = 0 := by
    change D3.realCharge q.physical z w s.Ω = 0
    simp only [D3.realCharge,LinearMap.add_apply,LinearMap.smul_apply,a,b,smul_zero,add_zero]
  rw [← (q.realOp z w).closedGraph_eq s.dense]
  simpa only [k,Submodule.coe_zero] using (q.realOp z w).on_graph s.Ω

theorem real_two_zero (q : Charges g e) (x : D)
    (h₀ : (q.realOp 1 0).act x = 0) (h₁ : (q.realOp 0 1).act x = 0) :
    s.energy x = 0 := by
  have k (z w : ℂ) (h : (q.realOp z w).act x = 0) :
      (D3.realCharge q.physical z w * D3.realCharge q.physical z w) x = 0 := by
    change D3.realCharge q.physical z w x = 0 at h
    rw [Module.End.mul_apply,h,map_zero]
  have a := k 1 0 h₀
  have b := k 0 1 h₁
  simp only [D3.charge_square,map_zero,map_one,one_mul,zero_mul,mul_zero,zero_smul,
    one_smul,zero_add,add_zero,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,smul_eq_zero,two_ne_zero,false_or,q.time] at a b
  have hz : s.energy x + s.energy x = 0 := by
    rw [show s.energy x + s.energy x =
        s.energy x + q.physical.P 3 x + (s.energy x - q.physical.P 3 x) by abel,a,b,add_zero]
  exact (smul_eq_zero.mp ((two_smul ℂ _).trans hz)).resolve_left two_ne_zero

theorem charge_kernel (q : Charges g e) (x : H) :
    (x,0) ∈ (q.realOp 1 0).unbounded.closure.graph ∧
    (x,0) ∈ (q.realOp 0 1).unbounded.closure.graph ↔
    x ∈ Submodule.span ℂ ({(s.Ω : H)} : Set H) := by
  constructor
  · rintro ⟨a,b⟩
    have closed := (Submodule.span ℂ ({(s.Ω : H)} : Set H)).closed_of_finiteDimensional
    apply closed.mem_of_tendsto (s.exhaust x)
    filter_upwards with n
    apply s.unique (s.cut.core (Nat.cast_nonneg n) x)
    apply real_two_zero q
    · exact Subtype.ext (((cut_graph (real_energy q 1 0) x 0).mp a n).trans (map_zero _))
    exact Subtype.ext (((cut_graph (real_energy q 0 1) x 0).mp b n).trans (map_zero _))
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  have k (z w : ℂ) : (c • (s.Ω:H),0) ∈ (q.realOp z w).unbounded.closure.graph := by
    simpa only [Prod.smul_mk,smul_zero] using
      (q.realOp z w).unbounded.closure.graph.smul_mem c (real_vacuum q z w)
  exact ⟨k 1 0,k 0 1⟩

#print axioms XuGap.EnergyUnits.real_vacuum
#print axioms XuGap.EnergyUnits.real_two_zero
#print axioms XuGap.EnergyUnits.charge_kernel

end EnergyUnits
end XuGap
