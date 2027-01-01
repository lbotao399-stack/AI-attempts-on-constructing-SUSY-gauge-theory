import TargetBilinearContacts.Observations

/-! A patch pair is a fixed word of the same array. The order of its two Grassmann factors is retained. -/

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
def pairWord (X : RawArray p n F) {m : ℕ} (hp : 0 < p m) (hh : 0 < h)
    (z : Cell × Cell) (u v : Bool) : Word X.R :=
  [(X.b (Pi.single (.bilinear u) 1), patch hp hh z.1),
   (X.b (Pi.single (.bilinear v) 1), patch hp hh z.2)]

theorem pair_apart (X : RawArray p n F) {m : ℕ} (hp : 0 < p m) (hh : 0 < h)
    {z : Cell × Cell} (hz : z ∈ farPairs hp hh) (u v : Bool) :
    Separate (p m) (pairWord X hp hh z u v) := by
  refine ⟨h,hh,?_,?_⟩
  · intro e he
    simp [pairWord] at he
    rcases he with rfl|rfl <;> exact patch_support hp hh _
  · unfold pairWord
    refine List.pairwise_cons.mpr ⟨?_,by simp⟩
    intro e he
    rw [List.mem_singleton] at he
    subst e
    exact fun _ hx _ hy => far_patches hp hh hz hx hy

theorem pack_site (X : RawArray p n F) {m : ℕ} (hp : 0 < p m) (hh : 0 < h)
    (j : ℕ) (hz : Blocks (F m j)) (u : Bool) (i : Cell)
    (x : Paper.Lattice (n m j)) (y : Space) (U : GaugeField (n m j*2)) :
    wrapped (p m) true (patch hp hh i) y •
        X.Φ m j (X.b (Pi.single (.bilinear u) 1)) x U +
      wrapped (p m) false (patch hp hh i) y •
        X.Φ m j (X.turn (-1,-1) • X.b (Pi.single (.bilinear u) 1)) x U =
      piece hp hh i y • site (F m j) u x := by
  rw [X.parity, X.target, row hz, site_even, ← add_smul, piece]

theorem pair_value (X : RawArray p n F) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m) (hh : 0 < h)
    (j : ℕ) (hz : Blocks (F m j)) (z : Cell × Cell) (u v : Bool) :
    X.value c b m j (pairWord X hp hh z u v) =
    probe (n m j) (p m / n m j) (b m j) c (F m j) (coeff hp hh z) u v := by
  unfold coeff
  rw [pair_read _ _ _ hc hz]
  simp only [RawArray.value, pairWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, pack_site X hp hh j hz, smul_smul]
  rfl

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.pairWord
#print axioms TargetBilinearContacts.pair_apart
#print axioms TargetBilinearContacts.pack_site
#print axioms TargetBilinearContacts.pair_value
