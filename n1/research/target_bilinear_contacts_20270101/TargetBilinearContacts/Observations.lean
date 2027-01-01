import TargetBilinearContacts.Mask

/-! Split the actual Paper.latticeCorrelation, with its prescribed order and power of the physical spacing. -/

namespace TargetBilinearContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
variable {Z : Matrix Paper.Field Paper.Field ℂ}
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
variable {h : ℝ}
variable {d : ℝ}
def probe (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Paper.Field Paper.Field ℂ)
    (g : Space → Space → ℂ) (u v : Bool) : ℂ :=
  latticeCorrelation (N := N) a β c Z (labels u v) (fun x => g (x 0) (x 1))

theorem probe_split (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Paper.Field Paper.Field ℂ)
    (hd : 0 < d) (hh : 0 < h) (u v : Bool) :
    probe N a β c Z (mask hd hh) u v +
        ∑ z ∈ farPairs hd hh, probe N a β c Z (coeff hd hh z) u v =
      zeroMode N a β c Z u v := by
  unfold probe zeroMode latticeCorrelation
  rw [Finset.sum_comm (s := farPairs hd hh), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul, ← mul_add, split]

theorem pair_read (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (hz : Blocks Z)
    (f g : Space → ℂ) (u v : Bool) :
    probe N a β c Z (fun x y => f x * g y) u v =
    read N β c hc ((∑ x, ((a:ℂ)^4 * f (position a x)) • site Z u x) *
      (∑ y, ((a:ℂ)^4 * g (position a y)) • site Z v y)) := by
  let K (x : Paper.Lattice N × Paper.Lattice N) := (a:ℂ)^8 *
    (f (position a x.1) * g (position a x.2)) *
    read N β c hc (site Z u x.1 * site Z v x.2)
  calc
    _ = ∑ x, K x := by
      unfold probe latticeCorrelation
      refine Fintype.sum_equiv (finTwoArrowEquiv _) _ K ?_
      intro x
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, labels]
      change (a:ℂ)^8 * (f (position a (x 0)) * g (position a (x 1))) * expectation β c
        (fun U => (∑ k, Z (.bilinear u) k • latticeField (x 0) U k) *
          (∑ k, Z (.bilinear v) k • latticeField (x 1) U k)) = _
      simp_rw [row hz]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [K, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
        map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.probe
#print axioms TargetBilinearContacts.probe_split
#print axioms TargetBilinearContacts.pair_read
