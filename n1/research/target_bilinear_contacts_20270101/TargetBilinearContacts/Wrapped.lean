import TargetBilinearContacts.Unity
import TargetBareTransport.Realize

/-! Parity and exact periodization of the original singleton word. No test varies with the cutoff. -/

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
theorem site_even (u : Bool) (x : Paper.Lattice N) :
    gluinoParity (site Z u x) = site Z u x := by
  simp only [site, bilinear, latticeField, map_sum, map_smul, map_sub, map_mul, map_nsmul, map_one]
  simp [gluinoParity, gluino, ExteriorAlgebra.map_apply_ι]

def singleton (X : RawArray p n F) {m : ℕ} (hp : 0 < p m) (u : Bool) : Word X.R :=
  [(X.b (Pi.single (.bilinear u) 1), unitTest hp)]

theorem apart (X : RawArray p n F) {m : ℕ} (hp : 0 < p m) (u : Bool) :
    Separate (p m) (singleton X hp u) := by
  refine ⟨1,zero_lt_one,?_,by simp [singleton]⟩
  intro e he
  simp only [singleton,List.mem_singleton] at he
  rw [he]
  exact unit_support hp

theorem wrap_site (X : RawArray p n F) {m : ℕ} (hp : 0 < p m)
    (j : ℕ) (h : Blocks (F m j)) (u : Bool)
    (x : Paper.Lattice (n m j)) (y : Space) (U : GaugeField (n m j*2)) :
    wrapped (p m) true (unitTest hp) y •
        X.Φ m j (X.b (Pi.single (.bilinear u) 1)) x U +
      wrapped (p m) false (unitTest hp) y •
        X.Φ m j (X.turn (-1,-1) • X.b (Pi.single (.bilinear u) 1)) x U =
      site (F m j) u x := by
  rw [X.parity, X.target, row h, site_even, ← add_smul, unit_period, one_smul]

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.site_even
#print axioms TargetBilinearContacts.singleton
#print axioms TargetBilinearContacts.apart
#print axioms TargetBilinearContacts.wrap_site
