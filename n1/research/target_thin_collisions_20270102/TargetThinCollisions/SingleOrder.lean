import TargetThinCollisions.Far

/-! At a fixed order a single strict radius suffices. The forward estimate has no hypothesis on word bounds. -/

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

def closePrice (c : SU2 → ℝ) (K : ℕ → ℕ → ℕ+) (β' : ℕ → ℕ → ℝ)
    (hc : IsCutoff c) (m : ℕ) (d h : ℝ) (j n : ℕ) : ℂ :=
  localWeight (K m n) (β' m n) hc (d / K m n) d h j

theorem necessary (hc : IsCutoff c) (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (s : scalar c K β' m j) (d h : ℝ) :
    slow (fun n => (K m n : ℝ)) (closePrice c K β' hc m d h j) := by
  refine positive_bound (fun n => (local_range _ _ _ _ _ _ _).1)
    ((upper_of ((slow.const hk (j.factorial:ℂ)).mul s)).mono ?_)
  exact Eventually.of_forall fun n =>
    (Complex.le_def.mp (local_range (K m n) (β' m n) hc (d / K m n) d h j).2).1

theorem sufficient (hc : IsCutoff c) (hp : 0 < p m) (hh : 0 < h)
    (hb : X.Bounded c β') (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (hz : ∀ᶠ n in atTop, Blocks (F m n)) (hr : ∀ᶠ n in atTop, recovery (F m n) (r n))
    (hv : ∀ u, slow (fun n => (K m n : ℝ)) (fun n => r n u))
    (v : upper (fun n => (K m n : ℝ)) (closePrice c K β' hc m (p m) h j)) :
    scalar c K β' m j := by
  have g : 0 < h / 13 := by positivity
  have b := exterior_slow hc hp g hb hk hz hr hv j
  refine positive_bound (fun n => polynomial_nonneg (K m n) (β' m n) hc j)
    ((v.add (upper_of b) hk).mono ?_)
  refine Eventually.of_forall fun n => ?_
  have hh' := squeeze (K m n) (β' m n) hc (p m / K m n) hp g j
  rw [show 13 * (h / 13) = h by ring] at hh'
  have h1 : 1 ≤ (j.factorial:ℂ) := by exact_mod_cast Nat.factorial_pos j
  exact (Complex.le_def.mp ((le_mul_of_one_le_left
    (polynomial_nonneg (K m n) (β' m n) hc j) h1).trans hh')).1

end
end TargetThinCollisions

#print axioms TargetThinCollisions.closePrice
#print axioms TargetThinCollisions.necessary
#print axioms TargetThinCollisions.sufficient
