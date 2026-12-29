import ChargeSecondDomain
import FluxCharges

/-!
# Anticommutators on the natural ordered product domains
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

def chargeProduct (A B : Ops D) (x y : H) : Prop :=
  ∃ u : H, (x,u) ∈ B.unbounded.closure.graph ∧ (u,y) ∈ A.unbounded.closure.graph

theorem cut_product_entry {A B : Ops D} (a : reducesEnergy s A) (b : reducesEnergy s B)
    {x y : H} (h : chargeProduct A B x y) (n : ℕ) :
    (A.act (B.act (s.cut.core (Nat.cast_nonneg n) x)) : H) = s.P n y := by
  obtain ⟨u,i,j⟩ := h
  exact (cut_graph (reduce_product a b) x y).mp (closed_composite a b i j) n

theorem anticommutator_cut {A B : Ops D} (a : reducesEnergy s A) (b : reducesEnergy s B)
    {x y z : H} (h : chargeProduct A B x y) (k : chargeProduct B A x z) (n : ℕ) :
    ((A.act * B.act + B.act * A.act) (s.cut.core (Nat.cast_nonneg n) x) : H) = s.P n (y+z) := by
  rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,Submodule.coe_add,
    cut_product_entry a b h n,cut_product_entry b a k n,map_add]

theorem anticommutator_zero {A B : Ops D} (a : reducesEnergy s A) (b : reducesEnergy s B)
    (nil : A.act * B.act + B.act * A.act = 0)
    {x y z : H} (h : chargeProduct A B x y) (k : chargeProduct B A x z) : y+z = 0 := by
  apply tendsto_nhds_unique (s.exhaust (y+z))
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have d := anticommutator_cut a b h k n
  rw [nil,LinearMap.zero_apply,Submodule.coe_zero] at d
  exact d

theorem closed_same (q : Charges g e) (i j : Fin 2) {x y z : H}
    (h : chargeProduct (q.Q i) (q.Q j) x y)
    (k : chargeProduct (q.Q j) (q.Q i) x z) : y + z = 0 :=
  anticommutator_zero (Q_energy q i) (Q_energy q j) (q.physical.qq i j) h k

theorem closed_same_star (q : Charges g e) (i j : Fin 2) {x y z : H}
    (h : chargeProduct (q.Q i).dagger (q.Q j).dagger x y)
    (k : chargeProduct (q.Q j).dagger (q.Q i).dagger x z) : y + z = 0 :=
  anticommutator_zero (bar_energy q i) (bar_energy q j) (q.physical.bb i j) h k

theorem closed_mixed (q : Charges g e) (i j : Fin 2) {x y z : H}
    (h : chargeProduct (q.Q i) (q.Q j).dagger x y)
    (k : chargeProduct (q.Q j).dagger (q.Q i) x z) :
    (x,y+z) ∈ ((2:ℂ) • momentumOp g i j).unbounded.closure.graph := by
  have a (n : ℕ) : (((2:ℂ) • momentumOp g i j).act
      (s.cut.core (Nat.cast_nonneg n) x):H) = s.P n (y+z) := by
    have b := anticommutator_cut (Q_energy q i) (bar_energy q j) h k n
    rw [q.mixed,← momentum_act] at b
    exact b
  let V := (2:ℂ) • momentumOp g i j
  refine (V.closed s.dense).1.mem_of_tendsto ((s.exhaust x).prodMk_nhds (s.exhaust (y+z))) ?_
  filter_upwards with n
  rw [← a n]
  exact LinearPMap.le_graph_of_le V.unbounded.le_closure
    (V.unbounded.mem_graph (s.cut.core (Nat.cast_nonneg n) x))

#print axioms XuGap.EnergyUnits.cut_product_entry
#print axioms XuGap.EnergyUnits.anticommutator_cut
#print axioms XuGap.EnergyUnits.anticommutator_zero
#print axioms XuGap.EnergyUnits.closed_same
#print axioms XuGap.EnergyUnits.closed_same_star
#print axioms XuGap.EnergyUnits.closed_mixed

end EnergyUnits
end XuGap
