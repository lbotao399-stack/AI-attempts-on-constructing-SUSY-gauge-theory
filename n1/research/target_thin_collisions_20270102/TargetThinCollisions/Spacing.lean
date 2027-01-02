import TargetThinCollisions.Sandwich

/-! Recover the separated reading on the identical array, including every power of the lattice spacing. -/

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
variable {d h a : ℝ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}

theorem neutral_power (N : ℕ+) (j : ℕ) :
    (neutral N)^j = ∑ x : Fin j → Paper.Lattice N, insertion x := by
  have e : neutral N = ∑ x : Paper.Lattice N, unitSite x := by
    unfold neutral full unitSite
    rw [← Finset.smul_sum,Finset.sum_comm]
  rw [e]
  simpa only [one_smul,Finset.prod_const_one,TargetThinSinglets.insertion] using
    TargetThinSinglets.expand (fun _ : Paper.Lattice N => (1 : ℂ)) unitSite j

theorem spatial_difference (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a : ℝ) (hd : 0 < d)
    (hh : 0 < h) (j : ℕ) :
    ((a:ℂ)^4)^j * exterior N β hc a hd hh j =
      ((a:ℂ)^4)^j * TargetCenteredSusceptibility.read N β c hc ((neutral N)^j) -
        TargetCenteredSusceptibility.read N β c hc (cluster N a hd hh j) := by
  rw [exterior_spatial,neutral_power,reassemble,TargetThinSinglets.diagonal,map_smul,
    smul_eq_mul,←mul_sub,map_sum,map_sum,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,smul_eq_mul,sub_mul,one_mul]

theorem scaled_exterior (X : RawArray p K F) (hc : IsCutoff c) (hp : 0 < p m)
    (hh : 0 < h) (hz : Blocks (F m n)) (hr : recovery (F m n) (r n)) (j : ℕ) :
    ((((p m / K m n : ℝ) : ℂ)^4)^j) *
        exterior (K m n) (β' m n) hc (p m / K m n) hp hh j =
      part X c β' hp hh r j apart n := by
  rw [spatial_difference,← remainder_read X hc hp hh n hz hr j,
    ← reading X hc hp n hz hr j]
  exact sub_eq_of_eq_add (split_sample X hc hp hh hz hr j)

end
end TargetThinCollisions

#print axioms TargetThinCollisions.neutral_power
#print axioms TargetThinCollisions.spatial_difference
#print axioms TargetThinCollisions.scaled_exterior
