import TargetThinSinglets.Ordered
import TargetThinSinglets.Measured

/-! A finite partition of the constant singlet in the original cutoff algebra. -/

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
abbrev Tag (hd : 0 < d) (hh : 0 < h) := Bool × ↥(tiles hd hh)

def deposit (N : ℕ+) (a : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ)
    {hd : 0 < d} {hh : 0 < h} (t : Tag hd hh) : Grassmann N :=
  ∑ x : Paper.Lattice N, (a:ℂ)^4 • (piece hd hh t.2 (position a x) • site Z t.1 x)

theorem cover (hd : 0 < d) (hh : 0 < h) (N : ℕ+) (a : ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (u : Bool) :
    ∑ i : ↥(tiles hd hh), deposit N a Z (hd := hd) (hh := hh) (u,i) =
    (a:ℂ)^4 • column N Z u := by
  unfold deposit column
  rw [Finset.sum_comm, Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← Finset.smul_sum, ← Finset.sum_smul,
    Finset.sum_coe_sort (f := fun i => piece hd hh i (position a x)), piece_sum, one_smul]

theorem patch_sum (hd : 0 < d) (hh : 0 < h) (N : ℕ+) (a : ℝ) {v : Bool → ℂ}
    (hr : recovery Z v) :
    ∑ t : Tag hd hh, (v t.1 / 2) • deposit N a Z t = (a:ℂ)^4 • neutral N := by
  rw [Fintype.sum_prod_type, ← calibrated N hr, Finset.smul_sum]
  refine sum_congr rfl fun u _ => ?_
  dsimp only
  rw [← Finset.smul_sum, cover]
  exact smul_comm _ _ _

end
end TargetThinSinglets

#print axioms TargetThinSinglets.Tag
#print axioms TargetThinSinglets.deposit
#print axioms TargetThinSinglets.cover
#print axioms TargetThinSinglets.patch_sum
