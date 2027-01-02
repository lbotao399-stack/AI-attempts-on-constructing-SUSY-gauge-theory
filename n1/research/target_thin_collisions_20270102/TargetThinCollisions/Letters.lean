import TargetThinCollisions.Weights

/-! A spatial insertion is the sum of exactly six oriented centered spin pairs. -/

namespace TargetThinCollisions
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding factors word
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
abbrev Colour := Fin 3 × Bool

theorem at_site (x : Paper.Lattice N) :
    unitSite x = ∑ i : Colour, TargetDistinctPairContacts.mark (x,i) 1 := by
  have a : ∑ v, bilinear x v = massSite x := by
    rw [Fintype.sum_bool]
    exact literalBilinears x (trivialField (N*2))
  rw [unitSite,a,site_word,smul_smul]
  norm_num

def attach (x : Fin j → Paper.Lattice N) (u : Fin j → Colour) : Fin j → Slot N :=
  fun i => (x i,u i)

theorem at_tuple (x : Fin j → Paper.Lattice N) :
    insertion x = ∑ u : Fin j → Colour, word (List.ofFn (attach x u)) 1 := by
  have a := TargetThinSinglets.product_sum (fun (_ : Fin j) (_ : Colour) => (1:ℂ))
    (fun i u => TargetDistinctPairContacts.mark (x i,u) 1)
  unfold TargetThinSinglets.insertion
  simp_rw [at_site]
  simpa only [one_smul,Finset.prod_const_one,word,List.map_ofFn,Function.comp_def,
    attach] using a

theorem spatial_price (β : ℝ) (hc : IsCutoff c) (x : Fin j → Paper.Lattice N) :
    TargetCenteredSusceptibility.read N β c hc (insertion x) =
      ∑ u : Fin j → Colour, weight β hc (attach x u) := by
  rw [at_tuple,map_sum]
  rfl

end
end TargetThinCollisions

#print axioms TargetThinCollisions.Colour
#print axioms TargetThinCollisions.at_site
#print axioms TargetThinCollisions.attach
#print axioms TargetThinCollisions.at_tuple
#print axioms TargetThinCollisions.spatial_price
