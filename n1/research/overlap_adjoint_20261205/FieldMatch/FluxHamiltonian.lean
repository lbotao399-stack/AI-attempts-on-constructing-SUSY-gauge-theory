import ChargeMaximal

/-!
# Recover the ambient Hamiltonian and smoothness from weak commutation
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

theorem hamiltonian_graph (s : Sector D) :
    s.Hamiltonian.unbounded.closure = s.G := by
  have rd : reducesEnergy s s.Hamiltonian := fun E h v => s.cut.reduce E h v
  have sd : s.Hamiltonian.dagger = s.Hamiltonian := (Ops.self_iff _).mpr s.symmetry
  have maximal : s.Hamiltonian.unbounded.adjoint = s.Hamiltonian.unbounded.closure := by
    rw [← s.Hamiltonian.closure_adjoint s.dense,maximal_dagger rd,sd]
  have formal := LinearPMap.adjoint_isFormalAdjoint s.self.dense_domain
  rw [show s.G.adjoint = s.G from s.self] at formal
  have low : s.G ≤ s.Hamiltonian.unbounded.closure := by
    rw [← maximal]
    apply LinearPMap.IsFormalAdjoint.le_adjoint (show Dense (s.Hamiltonian.unbounded.domain : Set H)
      from s.dense)
    apply LinearPMap.IsFormalAdjoint.symm
    intro u v
    obtain ⟨x,hx,hv⟩ := s.G.mem_graph_iff.mp (s.action v)
    change ⟪s.G u,(v : H)⟫_ℂ = ⟪(u:H),(s.energy v : H)⟫_ℂ
    dsimp only at hx hv
    rw [← hx,← hv]
    exact formal u x
  refine le_antisymm ?_ low
  have d : Dense (s.Hamiltonian.unbounded.closure.domain : Set H) := s.self.dense_domain.mono low.1
  have k := LinearPMap.adjoint_isFormalAdjoint d
  rw [s.Hamiltonian.closure_adjoint s.dense,maximal] at k
  conv_rhs => rw [← show s.G.adjoint = s.G from s.self]
  apply LinearPMap.IsFormalAdjoint.le_adjoint s.self.dense_domain
  apply LinearPMap.IsFormalAdjoint.symm
  intro v u
  obtain ⟨x,hx,hu⟩ := s.Hamiltonian.unbounded.closure.mem_graph_iff.mp
    (LinearPMap.le_graph_of_le low (s.G.mem_graph u))
  change ⟪s.Hamiltonian.unbounded.closure v,(u:H)⟫_ℂ = ⟪(v:H),s.G u⟫_ℂ
  dsimp only at hx hu
  rw [← hx,← hu]
  exact k v x

theorem energy_weak_graph (s : Sector D) (x y : H)
    (h : ∀ u : D, ⟪y,(u:H)⟫_ℂ = ⟪x,(s.energy u:H)⟫_ℂ) : (x,y) ∈ s.G.graph := by
  have rd : reducesEnergy s s.Hamiltonian := fun E t v => s.cut.reduce E t v
  have sd : s.Hamiltonian.dagger = s.Hamiltonian := (Ops.self_iff _).mpr s.symmetry
  have eq := maximal_dagger rd
  rw [s.Hamiltonian.closure_adjoint s.dense,sd,hamiltonian_graph] at eq
  rw [← eq]
  have k := s.Hamiltonian.unbounded.mem_adjoint_domain_of_exists x ⟨y,h⟩
  exact s.Hamiltonian.unbounded.adjoint.mem_graph_iff.mpr
    ⟨⟨x,k⟩,rfl,LinearPMap.adjoint_apply_eq s.dense _ h⟩

theorem energy_weak_smooth (s : Sector D) (A : D →ₗ[ℂ] H)
    (h : ∀ x u : D, ⟪A (s.energy x),(u:H)⟫_ℂ = ⟪A x,(s.energy u:H)⟫_ℂ) (x : D) :
    A x ∈ D := by
  rw [s.smooth]
  intro n
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    have k := energy_weak_graph s _ _ (h x)
    have d := LinearPMap.mem_domain_of_mem_graph k
    refine ⟨d,?_⟩
    have eq : s.G ⟨A x,d⟩ = A (s.energy x) :=
      s.G.mem_graph_snd_inj (s.G.mem_graph ⟨A x,d⟩) k rfl
    rw [eq,← map_add]
    exact ih _

#print axioms XuGap.EnergyUnits.hamiltonian_graph
#print axioms XuGap.EnergyUnits.energy_weak_graph
#print axioms XuGap.EnergyUnits.energy_weak_smooth

end EnergyUnits
end XuGap
