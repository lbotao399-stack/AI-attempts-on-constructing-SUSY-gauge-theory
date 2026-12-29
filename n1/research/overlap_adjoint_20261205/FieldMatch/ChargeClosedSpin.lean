import ChargePolarization

/-!
# The real graph is exactly the sum on the intersection of the two maximal domains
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

variable (q : Charges g e) (z w : ℂ)

theorem polar_adjoint :
    (chiralOp q z w).unbounded.closure.adjoint = (chiralOp q z w).dagger.unbounded.closure ∧
    (chiralOp q z w).dagger.unbounded.closure.adjoint = (chiralOp q z w).unbounded.closure := by
  rw [maximal_dagger (chiral_energy q z w),maximal_dagger (reflected_energy q z w),
    Ops.involution]
  exact ⟨rfl,rfl⟩

theorem polar_domain (x : H) :
    x ∈ (q.realOp z w).unbounded.closure.domain ↔
      x ∈ (chiralOp q z w).unbounded.closure.domain ∧
      x ∈ (chiralOp q z w).unbounded.closure.adjoint.domain := by
  rw [(polar_adjoint q z w).1,cut_squares (real_energy q z w),
    cut_squares (chiral_energy q z w),cut_squares (reflected_energy q z w)]
  simp_rw [polar_norm]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨⟨C,fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans (h n)⟩,
      ⟨C,fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans (h n)⟩⟩
  rintro ⟨⟨K,h⟩,⟨L,k⟩⟩
  exact ⟨K+L,fun n => add_le_add (h n) (k n)⟩

theorem polar_add {x u v : H} (a : (x,u) ∈ (chiralOp q z w).unbounded.closure.graph)
    (b : (x,v) ∈ (chiralOp q z w).unbounded.closure.adjoint.graph) :
    (x,u+v) ∈ (q.realOp z w).unbounded.closure.graph := by
  rw [(polar_adjoint q z w).1] at b
  apply (cut_graph (real_energy q z w) x _).mpr
  intro n
  rw [polar_sum,Submodule.coe_add,(cut_graph (chiral_energy q z w) x u).mp a n,
    (cut_graph (reflected_energy q z w) x v).mp b n,map_add]

theorem polar_graph (x y : H) :
    (x,y) ∈ (q.realOp z w).unbounded.closure.graph ↔
    ∃ u v : H, (x,u) ∈ (chiralOp q z w).unbounded.closure.graph ∧
      (x,v) ∈ (chiralOp q z w).unbounded.closure.adjoint.graph ∧ y = u+v := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := (polar_domain q z w x).mp (LinearPMap.mem_domain_of_mem_graph h)
    obtain ⟨u,hu⟩ := LinearPMap.mem_domain_iff.mp a
    obtain ⟨v,hv⟩ := LinearPMap.mem_domain_iff.mp b
    exact ⟨u,v,hu,hv,(q.realOp z w).unbounded.closure.mem_graph_snd_inj
      h (polar_add q z w hu hv) rfl⟩
  rintro ⟨u,v,a,b,rfl⟩
  exact polar_add q z w a b

theorem closed_chiral_nil (x y : H)
    (a : (x,y) ∈ (chiralOp q z w).unbounded.closure.graph) :
    (y,0) ∈ (chiralOp q z w).unbounded.closure.graph := by
  apply (cut_graph (chiral_energy q z w) y 0).mpr
  intro n
  have k : (chiralOp q z w).act (s.cut.core (Nat.cast_nonneg n) x) =
      s.cut.core (Nat.cast_nonneg n) y :=
    Subtype.ext ((cut_graph (chiral_energy q z w) x y).mp a n)
  rw [← k,← Module.End.mul_apply,chiral_nil,LinearMap.zero_apply,Submodule.coe_zero,map_zero]

#print axioms XuGap.EnergyUnits.polar_adjoint
#print axioms XuGap.EnergyUnits.polar_domain
#print axioms XuGap.EnergyUnits.polar_add
#print axioms XuGap.EnergyUnits.polar_graph
#print axioms XuGap.EnergyUnits.closed_chiral_nil

end EnergyUnits
end XuGap
