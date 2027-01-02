import TargetThinCollisions.Union
import TargetThinCollisions.Packing

/-! For a crowded tuple only a fixed initial segment need be inspected. Its order is independent of the cutoff and of the total occupation. -/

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

theorem prefix_charge {v : Fin j → Slot N} (a : ℝ) (hd : 0 < d) (hh : 0 < h)
    {l : ℕ} (u : packing hd hh < l) (f : Fin l ↪ Fin j)
    (z : ℂ) (hz : 0 ≤ z) :
    z ≤ ∑ e ∈ edges l, if hit a d h (f e.snd) (f e.fst) v then z else 0 := by
  have t := packed hd (show 0 < h / 13 by positivity)
    (locations a (shape (v ∘ f))) u
  rw [show 13 * (h / 13) = h by ring] at t
  have b := charge (v := v ∘ f) a d h z hz
  rw [if_pos t] at b
  exact b

theorem prefix_bound (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (a : ℝ)
    (hd : 0 < d) (hh : 0 < h) {l : ℕ} (u : packing hd hh < l) (f : Fin l ↪ Fin j)
    {i k : Fin j} (g : i ≠ k) :
    (j.factorial : ℂ) * (nativePoly N β c true).coeff j ≤
      (l.choose 2 : ℂ) * pairCost N β hc a d h i k := by
  rw [← total_weight β hc N j]
  calc
    _ ≤ ∑ v ∈ injective N j, ∑ e ∈ edges l,
        if hit a d h (f e.snd) (f e.fst) v then weight β hc v else 0 :=
      sum_le_sum fun v hv => prefix_charge a hd hh u f _ (weight_nn β hc (mem_filter.mp hv).2)
    _ = ∑ _e ∈ edges l, pairCost N β hc a d h i k := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun e he => ?_
      have ne : e.snd ≠ e.fst := (mem_Iio.mp (mem_sigma.mp he).2).ne
      rw [← Finset.sum_filter]
      exact all_pairs N β hc a d h (f.injective.ne ne) g
    _ = _ := by rw [sum_const,count_edges,nsmul_eq_mul]

end
end TargetThinCollisions

#print axioms TargetThinCollisions.prefix_charge
#print axioms TargetThinCollisions.prefix_bound
