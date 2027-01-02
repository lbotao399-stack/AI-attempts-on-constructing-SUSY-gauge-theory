import TargetThinSinglets.Cells
import TargetThinSinglets.Expansion

/-! Recover the same centered bilinear at each site before applying the vacuum map. -/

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
def unitSite (x : Paper.Lattice N) : Grassmann N :=
  (1/2 : ℂ) • ∑ v : Bool, bilinear x v

theorem sites {s : Bool → ℂ} (hr : recovery Z s) (x : Paper.Lattice N) :
    ∑ u : Bool, (s u / 2) • site Z u x = unitSite x := by
  have a : ∑ u : Bool, s u • site Z u x = ∑ v, bilinear x v := by
    simp_rw [site,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    unfold recovery at hr
    simp_rw [← Finset.sum_smul,hr,one_smul]
  rw [unitSite,← a,Finset.smul_sum]
  exact sum_congr rfl fun u _ => by rw [smul_smul]; congr 1; ring

def localMark (N : ℕ+) (a : ℝ) {hd : 0 < d} {hh : 0 < h} (i : Tile hd hh) :
    Grassmann N :=
  ∑ x : Paper.Lattice N, piece hd hh i (position a x) • unitSite x

theorem local_patch (N : ℕ+) (a : ℝ) {hd : 0 < d} {hh : 0 < h} (i : Tile hd hh)
    {s : Bool → ℂ} (hr : recovery Z s) :
    ∑ u, (s u / 2) • deposit N a Z (hd := hd) (hh := hh) (u,i) =
      (a:ℂ)^4 • localMark N a i := by
  simp only [deposit,localMark,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sites hr x,Finset.smul_sum,Finset.smul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [smul_comm (s u / 2), smul_comm (s u / 2)]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.unitSite
#print axioms TargetThinSinglets.sites
#print axioms TargetThinSinglets.localMark
#print axioms TargetThinSinglets.local_patch
