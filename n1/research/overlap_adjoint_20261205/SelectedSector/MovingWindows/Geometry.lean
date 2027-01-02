import MovingWindows.Score

/-! The entire coordinate injection and the held dimension are charged to the same connected cover, including wrapped tori. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 hiding Site
open Matrix Filter Topology
open PhysicalWindows (Coordinate cell distance radius roster)
open ActualPhysicalWindowResidual851
open ColumnWeights (project)
open WeightedWindows (windowRate shell budget)
open LocalRows (tau tau_nn)
open AxialCopies (bond)
open OrderedLinks (ordered slots Actual)
open HeldChart (speed physical_motion domain argument haar)
open SourceWeights (moment)
open scoped Matrix.Norms.Operator ContDiff
variable {m l n N P : ℕ} [NeZero m] [NeZero l] {t t₀ W L D K ρ μ M B T R g : ℝ}
    {o : ActualNativeFaceSelectorBall851.Site m}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {J I : Type} [Fintype J] [Fintype I] [DecidableEq I] [DecidableEq J]
    (links : J ↪ Link (l*m)) (loc : I ↪ Coordinate (l*m)) (order : J × Fin 3 ≃ I)
    (s : Finset J) {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : (Fin n → ℝ) → Coordinate (l*m) → ℝ}
    (same : ∀ i k, loc (order (i,k)) = (links i,k))
    (bound : ∀ i, tau P o (project (loc i)) ≤ L)

open OccupiedCover
open ActualNativeFaceSelectorBall851 (Site)
variable {X : Finset (Site m)}
    (region : ∀ i, cell l m (AxialCopies.center l) (loc i) ∈ X) (ho : o ∈ X)

def span (P r d : ℕ) := ((2*(r:ℝ)+1)*(1+d))^P

omit [Fintype I] [DecidableEq I] in
include region ho in
theorem weights (P r : ℕ) (i : I) :
    tau P o (project (loc i)) ≤ span P r (coverNumber r X) := by
  rw [tau,project,AxialCopies.cell_at]
  exact MayerRoots.transport (region i) ho r P

omit [DecidableEq I] in
include region in
theorem dimension (r : ℕ) :
    Fintype.card I ≤ coverNumber r X*(2*r+1)^4*(l^4*4*3) := by
  let fc := (Finset.univ : Finset ((Site l × Fin 4) × Fin 3))
  let e := loc.trans (PhysicalWindows.encode l m (AxialCopies.center l))
  have sub : Finset.univ.map e ⊆ X ×ˢ fc := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_product.mpr ⟨region j,Finset.mem_univ _⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_map,Finset.card_univ,Finset.card_product] at h
  have v : fc.card = l^4*4*3 := by
    rw [Finset.card_univ,Fintype.card_prod,Guarded.directions,Fintype.card_fin]
  rw [v] at h
  exact h.trans (Nat.mul_le_mul_right _ (ConnectedGas.size_le r X))

omit [DecidableEq I] [DecidableEq J] in
include order in
theorem held_dimension : 3*s.card ≤ Fintype.card I := by
  rw [← Fintype.card_congr order,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Finset.card_le_univ s)

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.span
#print axioms XuGap.MovingWindows.weights
#print axioms XuGap.MovingWindows.dimension
#print axioms XuGap.MovingWindows.held_dimension
