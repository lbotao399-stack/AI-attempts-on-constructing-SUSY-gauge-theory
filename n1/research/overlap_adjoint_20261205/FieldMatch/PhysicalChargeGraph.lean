import ChargeProduct

/-!
# The native chiral charges and every real polarization reduce the energy cuts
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

theorem Q_energy (q : Charges g e) (i : Fin 2) : reducesEnergy s (q.Q i) := by
  apply reduce_of_preserves
  · exact fun _ h v => (q.physical.preserve q.cut h (q.cut.core_fixed h v) i).1
  exact fun _ h v => (q.physical.preserve q.cut h (q.cut.core_fixed h v) i).2

theorem bar_energy (q : Charges g e) (i : Fin 2) : reducesEnergy s (q.Q i).dagger := by
  apply reduce_of_preserves
  · exact fun _ h v => (q.physical.preserve q.cut h (q.cut.core_fixed h v) i).2
  rw [(q.Q i).involution]
  exact fun _ h v => (q.physical.preserve q.cut h (q.cut.core_fixed h v) i).1

theorem chiral_closures (q : Charges g e) (i : Fin 2) :
    (q.Q i).unbounded.closure.adjoint = (q.Q i).dagger.unbounded.closure ∧
    (q.Q i).dagger.unbounded.closure.adjoint = (q.Q i).unbounded.closure := by
  rw [maximal_dagger (Q_energy q i),maximal_dagger (bar_energy q i),(q.Q i).involution]
  exact ⟨rfl,rfl⟩

theorem real_dagger (q : Charges g e) (z w : ℂ) :
    (q.realOp z w).dagger = q.realOp z w :=
  (Ops.self_iff _).mpr (D3.charge_sym q.physical z w)

theorem real_energy (q : Charges g e) (z w : ℂ) : reducesEnergy s (q.realOp z w) := by
  intro r h x
  change s.P r (D3.realCharge q.physical z w x) =
    (D3.realCharge q.physical z w (s.cut.core h x) : H)
  have i (j) : s.P r (q.physical.Q j x) =
      (q.physical.Q j (s.cut.core h x) : H) := Q_energy q j r h x
  have k (j) : s.P r (q.physical.bar j x) =
      (q.physical.bar j (s.cut.core h x) : H) := bar_energy q j r h x
  simp only [D3.realCharge,LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_add,
    Submodule.coe_smul,map_add,map_smul,i,k]

theorem real_self_adjoint (q : Charges g e) (z w : ℂ) :
    IsSelfAdjoint (q.realOp z w).unbounded.closure :=
  cut_self (real_energy q z w) (real_dagger q z w)

theorem real_square_graph (q : Charges g e) (z w : ℂ) (x y : H) :
    (∃ u : H, (x,u) ∈ (q.realOp z w).unbounded.closure.graph ∧
      (u,y) ∈ (q.realOp z w).unbounded.closure.graph) ↔
    ∀ n : ℕ,
      (((z * conj z) • (2 : ℂ) • (q.physical.P 0 + q.physical.P 3) +
      (z * conj w) • (2 : ℂ) • (q.physical.P 1 - Complex.I • q.physical.P 2) +
      (w * conj z) • (2 : ℂ) • (q.physical.P 1 + Complex.I • q.physical.P 2) +
      (w * conj w) • (2 : ℂ) • (q.physical.P 0 - q.physical.P 3))
      (s.cut.core (Nat.cast_nonneg n) x) : H) = s.P n y := by
  have a := real_energy q z w
  rw [← closed_square a (real_dagger q z w),cut_graph (reduce_product a a),← D3.charge_square]
  rfl

#print axioms XuGap.EnergyUnits.Q_energy
#print axioms XuGap.EnergyUnits.bar_energy
#print axioms XuGap.EnergyUnits.chiral_closures
#print axioms XuGap.EnergyUnits.real_dagger
#print axioms XuGap.EnergyUnits.real_energy
#print axioms XuGap.EnergyUnits.real_self_adjoint
#print axioms XuGap.EnergyUnits.real_square_graph

end EnergyUnits
end XuGap
