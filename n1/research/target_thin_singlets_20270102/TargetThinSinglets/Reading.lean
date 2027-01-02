import TargetThinSinglets.Slot

/-! The full repeated test gives an ordinary power of the shifted mark with the physical lattice spacing, also at multiplicity zero. -/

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
def direction (X : RawArray p K F) (r : Bool → ℂ) : X.R :=
  ∑ u, (r u / 2) • axis X u

theorem mode_direction (X : RawArray p K F) (hp : 0 < p m) (n : ℕ)
    (hz : Blocks (F m n)) (U : GaugeField (K m n * 2)) {r : Bool → ℂ}
    (hr : recovery (F m n) r) :
    mode X hp n U (direction X r) =
      ((p m / K m n : ℝ) : ℂ)^4 • neutral (K m n) := by
  rw [direction, map_sum, ← calibrated _ hr, smul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul, mode_axis _ _ _ hz, smul_comm]

def repeatWord (X : RawArray p K F) {m : ℕ} (hp : 0 < p m)
    (r : Bool → ℂ) (j : ℕ) : Word X.R :=
  List.replicate j (direction X r, unitTest hp)

theorem reading (X : RawArray p K F) (hc : IsCutoff c) (hp : 0 < p m) (n : ℕ)
    (hz : Blocks (F m n)) {r : Bool → ℂ} (hr : recovery (F m n) r) (j : ℕ) :
    X.value c β' m n (repeatWord X hp r j) =
      (((p m / K m n : ℝ) : ℂ)^4)^j *
        TargetCenteredSusceptibility.read (K m n) (β' m n) c hc ((neutral (K m n))^j) := by
  simp only [RawArray.value,repeatWord,List.map_replicate,List.prod_replicate]
  change expectation (β' m n) c (fun U => (mode X hp n U (direction X r))^j) = _
  simp_rw [mode_direction X hp n hz _ hr,smul_pow]
  rw [← read_eq _ hc, map_smul,smul_eq_mul]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.direction
#print axioms TargetThinSinglets.mode_direction
#print axioms TargetThinSinglets.repeatWord
#print axioms TargetThinSinglets.reading
