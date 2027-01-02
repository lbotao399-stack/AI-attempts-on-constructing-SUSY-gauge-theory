import TargetThinCollisions.Union
import TargetThinCollisions.Array

/-! A single ordered marginal replaces the union of all pair events, with quantitative unordered multiplicity. -/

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
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}

def specified (c : SU2 → ℝ) (K : ℕ → ℕ → ℕ+) (β' : ℕ → ℕ → ℝ)
    (hc : IsCutoff c) (m : ℕ) (d h : ℝ) (i k : Fin j) (n : ℕ) : ℂ :=
  pairCost (K m n) (β' m n) hc (d / K m n) d h i k

theorem marginal_test (hc : IsCutoff c) {i k : Fin j} (g : i < k)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (d h : ℝ) :
    slow (fun n => (K m n : ℝ)) (closePrice c K β' hc m d h j) ↔
      upper (fun n => (K m n : ℝ)) (specified c K β' hc m d h i k) := by
  constructor
  · intro v
    exact (upper_of v).mono (Eventually.of_forall fun n =>
      (Complex.le_def.mp (pair_sub (K m n) (β' m n) hc (d / K m n) d h g)).1)
  intro v
  have u := v.mul (slow.const hk (j.choose 2 : ℝ)) (fun _ => Nat.cast_nonneg _)
  refine positive_bound (fun n => (local_range _ _ _ _ _ _ _).1) (u.mono ?_)
  refine Eventually.of_forall fun n => ?_
  rw [Complex.ofReal_natCast]
  exact (Complex.le_def.mp
    (union_bound (K m n) (β' m n) hc (d / K m n) d h g.ne)).1

def front (c : SU2 → ℝ) (K : ℕ → ℕ → ℕ+) (β' : ℕ → ℕ → ℝ)
    (hc : IsCutoff c) (m : ℕ) (d h : ℝ) (hj : 2 ≤ j) : ℕ → ℂ :=
  specified c K β' hc m d h (⟨0,by omega⟩ : Fin j) ⟨1,by omega⟩

theorem first_test (hc : IsCutoff c) (hj : 2 ≤ j)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (d h : ℝ) :
    slow (fun n => (K m n : ℝ)) (closePrice c K β' hc m d h j) ↔
      upper (fun n => (K m n : ℝ)) (front c K β' hc m d h hj) :=
  marginal_test hc (i := (⟨0,by omega⟩ : Fin j)) (k := ⟨1,by omega⟩)
    (Fin.mk_lt_mk.mpr Nat.zero_lt_one) hk d h

end
end TargetThinCollisions

#print axioms TargetThinCollisions.specified
#print axioms TargetThinCollisions.marginal_test
#print axioms TargetThinCollisions.front
#print axioms TargetThinCollisions.first_test
