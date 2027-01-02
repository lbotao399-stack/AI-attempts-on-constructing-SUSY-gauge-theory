import TargetThinCollisions.Shapes

/-! A strict contact indicator, the smooth separated part and a positive comparison with exact factorial. -/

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

def localWeight (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ) (j : ℕ) : ℂ :=
  ∑ v ∈ injective N j with collision d h (locations a (shape v)), weight β hc v

def exterior (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a : ℝ) (hd : 0 < d)
    (hh : 0 < h) (j : ℕ) : ℂ :=
  ∑ v ∈ injective N j, (1 - collar hd hh (locations a (shape v))) * weight β hc v

theorem exterior_spatial (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a : ℝ) (hd : 0 < d)
    (hh : 0 < h) (j : ℕ) :
    exterior N β hc a hd hh j = ∑ x : Fin j → Paper.Lattice N,
      (1 - collar hd hh (locations a x)) *
        TargetCenteredSusceptibility.read N β c hc (insertion x) :=
  sum_spatial β hc (fun x => 1 - collar hd hh (locations a x)) fun v hv => by
    rw [collar_full hd hh (repeated hh v hv),sub_self]

theorem local_range (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a d h : ℝ) (j : ℕ) :
    0 ≤ localWeight N β hc a d h j ∧ localWeight N β hc a d h j ≤
      (j.factorial : ℂ) * (nativePoly N β c true).coeff j := by
  rw [← total_weight β hc N j,localWeight]
  exact ⟨sum_nonneg fun v hv => weight_nn β hc (mem_filter.mp (mem_filter.mp hv).1).2,
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun v hv _ => weight_nn β hc (mem_filter.mp hv).2⟩

theorem squeeze (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a : ℝ) (hd : 0 < d)
    (hh : 0 < h) (j : ℕ) :
    (j.factorial : ℂ) * (nativePoly N β c true).coeff j ≤
      localWeight N β hc a d (13*h) j + exterior N β hc a hd hh j := by
  rw [← total_weight β hc N j,localWeight,Finset.sum_filter,exterior,← Finset.sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  by_cases he : collision d (13*h) (locations a (shape v))
  · rw [if_pos he]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (collar_range hd hh _).2)
      (weight_nn β hc (mem_filter.mp hv).2))
  · rw [if_neg he,collar_off hd hh he,sub_zero,one_mul,zero_add]

end
end TargetThinCollisions

#print axioms TargetThinCollisions.localWeight
#print axioms TargetThinCollisions.exterior
#print axioms TargetThinCollisions.exterior_spatial
#print axioms TargetThinCollisions.local_range
#print axioms TargetThinCollisions.squeeze
