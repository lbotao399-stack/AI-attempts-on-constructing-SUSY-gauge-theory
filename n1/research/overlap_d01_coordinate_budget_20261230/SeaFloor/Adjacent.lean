import SeaFloor.Hops

/-! An undirected neighbour still determines its axis on the two-site torus. The orientation is unique only at larger periods. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
variable {n : ℕ} [NeZero n]

theorem coord_self (x : Site n) (μ : Fin 4) :
    coord (advance x μ) μ = coord x μ + 1 := by
  fin_cases μ <;> simp [ActualFiniteSU2OverlapU01.advance,coord]

theorem mod_step (hn : 2 ≤ n) (a : Fin n) : a + 1 ≠ a := by
  have o : (1:Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt hn
  intro e
  have z : (1:Fin n) = 0 := add_left_cancel (e.trans (add_zero a).symm)
  rw [z] at o
  contradiction

theorem edge_open (hn : 2 ≤ n) (x : Site n) (μ : Fin 4) : x ≠ advance x μ := by
  intro e
  exact mod_step hn (coord x μ) ((coord_self x μ).symm.trans (congrArg (coord · μ) e.symm))

def Adjacent (x y : Site n) (μ : Fin 4) : Prop :=
  y = advance x μ ∨ x = advance y μ

theorem axis_unique (hn : 2 ≤ n) {x y : Site n} {μ ν : Fin 4}
    (a : Adjacent x y μ) (b : Adjacent x y ν) : μ = ν := by
  by_contra h
  have e : coord y μ = coord x μ := by
    rcases b with rfl|rfl
    · exact advance_coord_other _ _ _ (Ne.symm h)
    · exact (advance_coord_other _ _ _ (Ne.symm h)).symm
  rcases a with rfl|rfl
  · rw [coord_self] at e
    exact mod_step hn _ e
  · rw [coord_self] at e
    exact mod_step hn _ e.symm

theorem no_return (hn : 3 ≤ n) (x : Site n) (μ : Fin 4) :
    x ≠ advance (advance x μ) μ := by
  intro e
  have t : coord x μ = coord (advance (advance x μ) μ) μ := congrArg (coord · μ) e
  rw [coord_self,coord_self,add_assoc] at t
  have z : (1:Fin n) + 1 = 0 := add_left_cancel (t.symm.trans (add_zero _).symm)
  have o : (1:Fin n).val = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
  have s : ((1:Fin n) + 1).val = 2 := by
    rw [Fin.val_add,o]
    exact Nat.mod_eq_of_lt hn
  rw [z] at s
  contradiction

#print axioms XuGap.SeaFloor.coord_self
#print axioms XuGap.SeaFloor.mod_step
#print axioms XuGap.SeaFloor.edge_open
#print axioms XuGap.SeaFloor.Adjacent
#print axioms XuGap.SeaFloor.axis_unique
#print axioms XuGap.SeaFloor.no_return

end XuGap.SeaFloor
