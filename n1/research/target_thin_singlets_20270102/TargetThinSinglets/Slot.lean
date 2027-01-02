import TargetThinSinglets.Marks

/-! One physical insertion summed with the compact test from the two-point argument. The parity identity moves the second branch inside a linear map. -/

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
def mode (X : RawArray p K F) {m : ℕ} (hp : 0 < p m)
    (n : ℕ) (U : GaugeField (K m n * 2)) : X.R →ₗ[ℂ] Grassmann (K m n) where
  toFun v := ∑ x : Paper.Lattice (K m n), ((p m / K m n : ℝ) : ℂ)^4 •
    (wrapped (p m) true (unitTest hp) (position (p m / K m n) x) • X.Φ m n v x U +
      wrapped (p m) false (unitTest hp) (position (p m / K m n) x) •
        X.Φ m n (X.turn (-1,-1) • v) x U)
  map_add' v w := by
    simp only [X.parity,map_add,Pi.add_apply,smul_add,Finset.sum_add_distrib]
    abel
  map_smul' z v := by
    simp only [X.parity,map_smul,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [smul_add,smul_smul]
    module

def axis (X : RawArray p K F) (u : Bool) : X.R :=
  X.b (Pi.single (.bilinear u) 1)

theorem mode_axis (X : RawArray p K F) (hp : 0 < p m) (n : ℕ)
    (hz : Blocks (F m n)) (U : GaugeField (K m n * 2)) (u : Bool) :
    mode X hp n U (axis X u) =
      ((p m / K m n : ℝ) : ℂ)^4 • column (K m n) (F m n) u := by
  simp only [mode, LinearMap.coe_mk, AddHom.coe_mk, axis, wrap_site X hp n hz, column,
    Finset.smul_sum]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.mode
#print axioms TargetThinSinglets.axis
#print axioms TargetThinSinglets.mode_axis
