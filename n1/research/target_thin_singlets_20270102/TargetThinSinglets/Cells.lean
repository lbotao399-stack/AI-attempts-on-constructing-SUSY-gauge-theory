import TargetThinSinglets.Packets

/-! A scalar partition of unity on ordered tuples of torus points. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
variable {d h : ℝ} {j : ℕ}
open Classical
abbrev Tile (hd : 0 < d) (hh : 0 < h) := ↥(tiles hd hh)

def clear {hd : 0 < d} {hh : 0 < h} (v : Fin j → Tile hd hh) : Prop :=
  ∀ i k, i < k → ((v i).val,(v k).val) ∈ farPairs hd hh

def bump {hd : 0 < d} {hh : 0 < h} (v : Fin j → Tile hd hh) (x : Fin j → Space) : ℂ :=
  ∏ i, piece hd hh (v i) (x i)

theorem bump_nn {hd : 0 < d} {hh : 0 < h} (v : Fin j → Tile hd hh)
    (x : Fin j → Space) : 0 ≤ bump v x :=
  Finset.prod_nonneg fun _ _ => piece_nonneg hd hh _ _

theorem bump_unit (hd : 0 < d) (hh : 0 < h) (x : Fin j → Space) :
    ∑ v : Fin j → Tile hd hh, bump v x = 1 := by
  have a (i : Fin j) : ∑ u : Tile hd hh, piece hd hh u (x i) = 1 := by
    rw [Finset.sum_coe_sort (f := fun u => piece hd hh u (x i)), piece_sum]
  have b := Fintype.prod_sum (fun (i : Fin j) (u : Tile hd hh) => piece hd hh u (x i))
  simpa only [bump,a,Finset.prod_const_one] using b.symm

def collar (hd : 0 < d) (hh : 0 < h) (x : Fin j → Space) : ℂ :=
  ∑ v : Fin j → Tile hd hh with ¬ clear v, bump v x

theorem collar_range (hd : 0 < d) (hh : 0 < h) (x : Fin j → Space) :
    0 ≤ collar hd hh x ∧ collar hd hh x ≤ 1 := by
  constructor
  · exact sum_nonneg fun v _ => bump_nn v x
  · rw [← bump_unit hd hh x]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => bump_nn i x

end
end TargetThinSinglets

#print axioms TargetThinSinglets.Tile
#print axioms TargetThinSinglets.clear
#print axioms TargetThinSinglets.bump
#print axioms TargetThinSinglets.bump_nn
#print axioms TargetThinSinglets.bump_unit
#print axioms TargetThinSinglets.collar
#print axioms TargetThinSinglets.collar_range
