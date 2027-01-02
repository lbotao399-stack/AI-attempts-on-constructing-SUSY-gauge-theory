import TargetThinSinglets.Tuples

/-! The weighted signed sum on the original sites, with one common vacuum divisor. -/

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
def locations (a : ℝ) (x : Fin j → Paper.Lattice N) : Fin j → Space :=
  fun i => position a (x i)

def insertion (x : Fin j → Paper.Lattice N) : Grassmann N :=
  (List.ofFn fun i => unitSite (x i)).prod

def diagonal (N : ℕ+) (a : ℝ) (hd : 0 < d) (hh : 0 < h) (j : ℕ) :
    Grassmann N :=
  ((a:ℂ)^4)^j • ∑ x : Fin j → Paper.Lattice N,
    collar hd hh (locations a x) • insertion x

theorem single_packet (N : ℕ+) (a : ℝ) {hd : 0 < d} {hh : 0 < h}
    (t : Fin j → Tile hd hh) :
    packet N a t = ((a:ℂ)^4)^j • ∑ x : Fin j → Paper.Lattice N,
      bump t (locations a x) • insertion x := by
  have h := product_sum
    (fun i (x : Paper.Lattice N) => (a:ℂ)^4 * piece hd hh (t i) (position a x))
    (fun _ x => unitSite x)
  simp only [mul_smul, ← Finset.smul_sum, Finset.prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin] at h
  simp only [packet,localMark,h]
  simp only [Finset.smul_sum,smul_smul,locations,bump,insertion]

theorem reassemble (N : ℕ+) (a : ℝ) (hd : 0 < d) (hh : 0 < h) (j : ℕ) :
    cluster N a hd hh j = diagonal N a hd hh j := by
  unfold cluster diagonal collar
  simp_rw [single_packet,Finset.sum_smul]
  rw [← Finset.smul_sum, Finset.sum_comm]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.locations
#print axioms TargetThinSinglets.insertion
#print axioms TargetThinSinglets.diagonal
#print axioms TargetThinSinglets.single_packet
#print axioms TargetThinSinglets.reassemble
